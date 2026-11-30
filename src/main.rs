#![cfg_attr(not(test), windows_subsystem = "windows")]

use std::cmp::Ordering;
use std::env;
use std::fs::{self, File};
use std::io::{self, BufWriter, Write};
use std::path::{Path, PathBuf};

use html5gum::{SpanBound, StartTag, Token, Tokenizer};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

const DEFAULT_OUTPUT: &str = "TG_Messages.txt";
const UNEXPORTED_DESC: &str = "Not included, change data exporting settings to download.";
const REPLY_SNIPPET_CHARS: usize = 72;

#[derive(Debug, Clone, Default)]
struct MediaItem {
    kind: String,
    title: String,
    status: String,
    desc: String,
}

impl MediaItem {
    fn format_label(&self) -> String {
        let base_kind = match self.title.as_str() {
            "Sticker" => "Стикер",
            "Photo" => "Фото",
            "Video message" => "Видеосообщение",
            "Video file" => "Видео",
            "Voice message" => "Голосовое",
            "Audio file" => "Аудио",
            "Animation" => "GIF",
            _ if !self.kind.is_empty() => self.kind.as_str(),
            _ => "Медиа",
        };

        let is_named_file = !self.title.is_empty()
            && !matches!(
                self.title.as_str(),
                "Sticker"
                    | "Photo"
                    | "Video message"
                    | "Video file"
                    | "Voice message"
                    | "Audio file"
                    | "Animation"
                    | "Contact"
                    | "Location"
                    | "Poll"
                    | "Game"
                    | "Call"
            );

        let mut detail = String::new();
        if is_named_file {
            detail.push_str(&self.title);
        }
        if !self.status.is_empty() {
            if !detail.is_empty() {
                detail.push_str(" (");
                detail.push_str(&self.status);
                detail.push(')');
            } else {
                detail.push_str(&self.status);
            }
        }
        if !self.desc.is_empty() && self.desc != UNEXPORTED_DESC {
            if !detail.is_empty() {
                detail.push_str(" — ");
            }
            detail.push_str(&self.desc);
        }

        if detail.is_empty() {
            format!("[{base_kind}]")
        } else {
            format!("[{base_kind}: {detail}]")
        }
    }
}

#[derive(Debug, Clone, Default)]
struct ForwardedBlock {
    author: Option<String>,
    date: String,
    media: Vec<MediaItem>,
    text: String,
}

#[derive(Debug, Clone, Default)]
struct Reaction {
    emoji: String,
    authors: Vec<String>,
}

#[derive(Debug, Clone, Default)]
struct Message {
    id: Option<i64>,
    sort_ts: Option<u64>,
    date_display: String,
    inferred_date: bool,
    author: Option<String>,
    is_joined: bool,
    is_service: bool,
    reply_to_id: Option<i64>,
    forwarded: Option<ForwardedBlock>,
    media: Vec<MediaItem>,
    text: String,
    reactions: Vec<Reaction>,
    file_idx: usize,
    msg_idx: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DivKind {
    MsgRoot,
    MsgBody,
    ServiceBody,
    Date,
    FromName,
    ReplyTo,
    ForwardedBody,
    Media,
    MediaTitle,
    MediaDesc,
    MediaStatus,
    Text,
    ReactionInitials,
    Other,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SpanKind {
    ForwardedDate,
    Reactions,
    Reaction,
    Emoji,
    Other,
}

#[derive(Default)]
struct LinkBuf {
    href: String,
    label: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Action {
    Convert {
        files: Vec<PathBuf>,
        out_path: Option<PathBuf>,
        from_shell: bool,
    },
    SetupMenuDialog,
    InstallMenu,
    UninstallMenu,
}

fn has_class(classes: &str, target: &str) -> bool {
    classes.split_ascii_whitespace().any(|c| c == target)
}

fn attr_str<S: SpanBound>(tag: &StartTag<S>, key: &[u8]) -> Option<String> {
    tag.attributes
        .get(key)
        .map(|v| String::from_utf8_lossy(&v.value).into_owned())
}

fn parse_msg_id(raw: &str) -> Option<i64> {
    let tail = raw.strip_prefix("message")?;
    tail.parse::<i64>().ok()
}

fn parse_go_to_id(href: &str) -> Option<i64> {
    let idx = href.find("#go_to_message")?;
    let rest = &href[idx + "#go_to_message".len()..];
    let digits_end = rest
        .bytes()
        .position(|b| !b.is_ascii_digit())
        .unwrap_or(rest.len());
    if digits_end == 0 {
        return None;
    }
    rest[..digits_end].parse::<i64>().ok()
}

/// Разбор "26.12.2025 22:07:54 UTC+08:00" или "26.12.2025 22:07"
/// напрямую по ASCII-байтам без regex и внешних крейтов.
fn parse_tg_date(raw: &str) -> Option<(u64, String)> {
    let clean = raw.split("UTC").next()?.trim();
    let b = clean.as_bytes();
    // "DD.MM.YYYY HH:MM" -> 16 байт, "DD.MM.YYYY HH:MM:SS" -> 19 байт
    if b.len() < 16 || b[2] != b'.' || b[5] != b'.' || b[10] != b' ' || b[13] != b':' {
        return None;
    }
    let d = two_digits(&b[0..2])?;
    let m = two_digits(&b[3..5])?;
    let y = four_digits(&b[6..10])?;
    let hh = two_digits(&b[11..13])?;
    let mm = two_digits(&b[14..16])?;
    let ss = if b.len() >= 19 && b[16] == b':' {
        two_digits(&b[17..19])?
    } else {
        0
    };

    let packed = y * 10_000_000_000
        + m * 100_000_000
        + d * 1_000_000
        + hh * 10_000
        + mm * 100
        + ss;
    let formatted = format!("{d:02}.{m:02}.{y:04} {hh:02}:{mm:02}:{ss:02}");
    Some((packed, formatted))
}

fn two_digits(s: &[u8]) -> Option<u64> {
    if s.len() == 2 && s[0].is_ascii_digit() && s[1].is_ascii_digit() {
        Some(((s[0] - b'0') * 10 + (s[1] - b'0')) as u64)
    } else {
        None
    }
}

fn four_digits(s: &[u8]) -> Option<u64> {
    if s.len() == 4 && s.iter().all(|c| c.is_ascii_digit()) {
        Some(
            (s[0] - b'0') as u64 * 1000
                + (s[1] - b'0') as u64 * 100
                + (s[2] - b'0') as u64 * 10
                + (s[3] - b'0') as u64,
        )
    } else {
        None
    }
}

fn legacy_or_media_kind(classes: &str) -> Option<&'static str> {
    for tok in classes.split_ascii_whitespace() {
        let kind = match tok {
            "photo_wrap" | "media_photo" => Some("Фото"),
            "sticker_wrap" => Some("Стикер"),
            "animated_wrap" => Some("GIF"),
            "voice_message" | "media_voice_message" => Some("Голосовое"),
            "round_video" | "media_video_message" => Some("Видеосообщение"),
            "video_file_wrap" | "media_video_file" | "media_video" => Some("Видео"),
            "media_audio_file" => Some("Аудио"),
            "media_contact" => Some("Контакт"),
            "media_location" => Some("Геолокация"),
            "media_poll" => Some("Опрос"),
            "media_game" => Some("Игра"),
            "media_call" => Some("Звонок"),
            "media_file" => Some("Файл"),
            _ => None,
        };
        if kind.is_some() {
            return kind;
        }
    }
    None
}

fn clean_inline_ws(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut prev_space = true;
    for ch in raw.chars() {
        if ch == '\u{200e}' || ch == '\u{200f}' {
            continue;
        }
        if ch.is_whitespace() {
            if !prev_space {
                out.push(' ');
                prev_space = true;
            }
        } else {
            out.push(ch);
            prev_space = false;
        }
    }
    if out.ends_with(' ') {
        out.pop();
    }
    out
}

fn clean_multiline_text(raw: &str) -> String {
    let mut lines: Vec<String> = Vec::new();
    let mut empty_run = 0usize;
    for line in raw.split('\n') {
        let cleaned = clean_inline_ws(line);
        if cleaned.is_empty() {
            if !lines.is_empty() && empty_run == 0 {
                lines.push(String::new());
                empty_run = 1;
            }
        } else {
            lines.push(cleaned);
            empty_run = 0;
        }
    }
    while lines.last().is_some_and(|l| l.is_empty()) {
        lines.pop();
    }
    lines.join("\n")
}

/// Нормализует чанк обычного HTML-текста: сырые '\n'/'\r' из форматирования HTML
/// заменяются на пробел (реальные переносы приходят из `<br>`).
fn push_html_text(dst: &mut String, chunk: &str) {
    for ch in chunk.chars() {
        if ch == '\u{200e}' || ch == '\u{200f}' {
            continue;
        }
        if ch == '\r' || ch == '\n' || ch == '\t' || ch == '\u{a0}' {
            dst.push(' ');
        } else {
            dst.push(ch);
        }
    }
}

fn push_unique_media(list: &mut Vec<MediaItem>, item: MediaItem) {
    let label = item.format_label();
    if !list.iter().any(|m| m.format_label() == label) {
        list.push(item);
    }
}

fn is_service_link_placeholder(text: &str) -> bool {
    matches!(
        clean_inline_ws(text).to_ascii_lowercase().as_str(),
        "this message" | "это сообщение"
    )
}

fn parse_html(html: &str, file_idx: usize) -> Vec<Message> {
    let mut messages = Vec::new();
    let mut cur: Option<Message> = None;
    let mut div_stack: Vec<DivKind> = Vec::new();
    let mut span_stack: Vec<SpanKind> = Vec::new();

    let mut cur_author_buf = String::new();
    let mut cur_fwd_author_buf = String::new();
    let mut cur_media: Option<MediaItem> = None;
    let mut cur_reaction: Option<Reaction> = None;
    let mut cur_link: Option<LinkBuf> = None;
    let mut cur_service_link_id: Option<i64> = None;

    for token in Tokenizer::new(html).flatten() {
        match token {
            Token::StartTag(tag) => {
                let is_div = tag.name.eq_ignore_ascii_case(b"div");
                let is_span = tag.name.eq_ignore_ascii_case(b"span");
                let is_br = tag.name.eq_ignore_ascii_case(b"br");
                let is_a = tag.name.eq_ignore_ascii_case(b"a");
                let is_img = tag.name.eq_ignore_ascii_case(b"img");

                if cur.is_none() {
                    if is_div {
                        if let Some(classes) = attr_str(&tag, b"class") {
                            if has_class(&classes, "message") {
                                let id = attr_str(&tag, b"id").and_then(|s| parse_msg_id(&s));
                                let is_service = has_class(&classes, "service");
                                let is_joined = has_class(&classes, "joined");
                                cur = Some(Message {
                                    id,
                                    is_service,
                                    is_joined,
                                    file_idx,
                                    msg_idx: messages.len(),
                                    ..Default::default()
                                });
                                div_stack.clear();
                                span_stack.clear();
                                cur_author_buf.clear();
                                cur_fwd_author_buf.clear();
                                cur_media = None;
                                cur_reaction = None;
                                cur_link = None;
                                cur_service_link_id = None;
                                div_stack.push(DivKind::MsgRoot);
                            }
                        }
                    }
                    continue;
                }

                let Some(msg) = cur.as_mut() else {
                    continue;
                };
                let in_forwarded = div_stack.contains(&DivKind::ForwardedBody);
                let in_text = div_stack.last() == Some(&DivKind::Text);
                let in_service_body = div_stack.last() == Some(&DivKind::ServiceBody);
                let in_reply_to = div_stack.last() == Some(&DivKind::ReplyTo);

                if is_img {
                    if span_stack.last() == Some(&SpanKind::Emoji) {
                        if let Some(r) = cur_reaction.as_mut() {
                            if r.emoji.trim().is_empty() {
                                if let Some(alt) = attr_str(&tag, b"alt")
                                    .or_else(|| attr_str(&tag, b"title"))
                                {
                                    push_html_text(&mut r.emoji, &alt);
                                }
                            }
                        }
                    }
                    continue;
                }

                if is_br {
                    if let Some(link) = cur_link.as_mut() {
                        link.label.push('\n');
                    } else if in_text {
                        if in_forwarded {
                            if let Some(fwd) = msg.forwarded.as_mut() {
                                fwd.text.push('\n');
                            }
                        } else {
                            msg.text.push('\n');
                        }
                    } else if in_service_body {
                        msg.text.push(' ');
                    }
                    continue;
                }

                if is_a {
                    let href = attr_str(&tag, b"href").unwrap_or_default();
                    if in_reply_to {
                        if let Some(target_id) = parse_go_to_id(&href) {
                            msg.reply_to_id = Some(target_id);
                        }
                    } else if in_service_body {
                        cur_service_link_id = parse_go_to_id(&href);
                    } else if in_text {
                        cur_link = Some(LinkBuf {
                            href,
                            label: String::new(),
                        });
                    } else if let Some(classes) = attr_str(&tag, b"class") {
                        // Загруженные медиа в старых/полных экспортах бывают на <a>
                        if let Some(kind) = legacy_or_media_kind(&classes) {
                            let item = MediaItem {
                                kind: kind.to_string(),
                                ..Default::default()
                            };
                            if in_forwarded {
                                if let Some(fwd) = msg.forwarded.as_mut() {
                                    push_unique_media(&mut fwd.media, item);
                                }
                            } else {
                                push_unique_media(&mut msg.media, item);
                            }
                        }
                    }
                    continue;
                }

                if is_span {
                    let classes = attr_str(&tag, b"class").unwrap_or_default();
                    let kind = if div_stack.last() == Some(&DivKind::FromName)
                        && in_forwarded
                        && has_class(&classes, "date")
                    {
                        if let Some(title) = attr_str(&tag, b"title") {
                            if let Some((_, formatted)) = parse_tg_date(&title) {
                                if let Some(fwd) = msg.forwarded.as_mut() {
                                    fwd.date = formatted;
                                }
                            }
                        }
                        SpanKind::ForwardedDate
                    } else if has_class(&classes, "reactions") {
                        SpanKind::Reactions
                    } else if span_stack.contains(&SpanKind::Reactions)
                        && has_class(&classes, "reaction")
                    {
                        cur_reaction = Some(Reaction::default());
                        SpanKind::Reaction
                    } else if span_stack.contains(&SpanKind::Reaction)
                        && has_class(&classes, "emoji")
                    {
                        SpanKind::Emoji
                    } else {
                        SpanKind::Other
                    };
                    span_stack.push(kind);
                    continue;
                }

                if is_div {
                    let classes = attr_str(&tag, b"class").unwrap_or_default();
                    let in_media = div_stack.contains(&DivKind::Media);

                    let kind = if msg.is_service
                        && div_stack.len() == 1
                        && has_class(&classes, "body")
                    {
                        DivKind::ServiceBody
                    } else if !in_forwarded
                        && !in_media
                        && has_class(&classes, "forwarded")
                        && has_class(&classes, "body")
                    {
                        msg.forwarded = Some(ForwardedBlock::default());
                        cur_fwd_author_buf.clear();
                        DivKind::ForwardedBody
                    } else if !in_media && has_class(&classes, "date") {
                        if let Some(title) = attr_str(&tag, b"title") {
                            if let Some((packed, formatted)) = parse_tg_date(&title) {
                                if in_forwarded {
                                    if let Some(fwd) = msg.forwarded.as_mut() {
                                        fwd.date = formatted;
                                    }
                                } else {
                                    msg.sort_ts = Some(packed);
                                    msg.date_display = formatted;
                                }
                            }
                        }
                        DivKind::Date
                    } else if !in_media && has_class(&classes, "from_name") {
                        if in_forwarded {
                            cur_fwd_author_buf.clear();
                        } else {
                            cur_author_buf.clear();
                        }
                        DivKind::FromName
                    } else if !in_forwarded && !in_media && has_class(&classes, "reply_to") {
                        DivKind::ReplyTo
                    } else if !in_media && has_class(&classes, "media") {
                        cur_media = Some(MediaItem {
                            kind: legacy_or_media_kind(&classes)
                                .unwrap_or("Медиа")
                                .to_string(),
                            ..Default::default()
                        });
                        DivKind::Media
                    } else if in_media && has_class(&classes, "title") {
                        DivKind::MediaTitle
                    } else if in_media && has_class(&classes, "description") {
                        DivKind::MediaDesc
                    } else if in_media && has_class(&classes, "status") {
                        DivKind::MediaStatus
                    } else if !in_media && has_class(&classes, "text") {
                        DivKind::Text
                    } else if span_stack.contains(&SpanKind::Reaction)
                        && has_class(&classes, "initials")
                    {
                        if let (Some(r), Some(author_name)) =
                            (cur_reaction.as_mut(), attr_str(&tag, b"title"))
                        {
                            let name = clean_inline_ws(&author_name);
                            if !name.is_empty() {
                                r.authors.push(name);
                            }
                        }
                        DivKind::ReactionInitials
                    } else if !in_forwarded
                        && !in_media
                        && div_stack.len() == 1
                        && has_class(&classes, "body")
                    {
                        DivKind::MsgBody
                    } else {
                        if !in_media {
                            if let Some(kind) = legacy_or_media_kind(&classes) {
                                let item = MediaItem {
                                    kind: kind.to_string(),
                                    ..Default::default()
                                };
                                if in_forwarded {
                                    if let Some(fwd) = msg.forwarded.as_mut() {
                                        push_unique_media(&mut fwd.media, item);
                                    }
                                } else {
                                    push_unique_media(&mut msg.media, item);
                                }
                            }
                        }
                        DivKind::Other
                    };

                    div_stack.push(kind);
                }
            }

            Token::EndTag(tag) => {
                let Some(msg) = cur.as_mut() else {
                    continue;
                };
                let in_forwarded = div_stack.contains(&DivKind::ForwardedBody);

                if tag.name.eq_ignore_ascii_case(b"a") {
                    if let Some(link) = cur_link.take() {
                        let label = clean_inline_ws(&link.label);
                        let href = link.href.trim();
                        let rendered = if href.is_empty() {
                            label
                        } else if label.is_empty()
                            || href == label
                            || href.strip_prefix("mailto:") == Some(label.as_str())
                        {
                            href.strip_prefix("mailto:").unwrap_or(href).to_string()
                        } else {
                            format!("[{label}]({href})")
                        };
                        if in_forwarded {
                            if let Some(fwd) = msg.forwarded.as_mut() {
                                fwd.text.push_str(&rendered);
                            }
                        } else {
                            msg.text.push_str(&rendered);
                        }
                    } else {
                        cur_service_link_id = None;
                    }
                    continue;
                }

                if tag.name.eq_ignore_ascii_case(b"span") {
                    if let Some(popped) = span_stack.pop() {
                        if popped == SpanKind::Reaction {
                            if let Some(mut r) = cur_reaction.take() {
                                r.emoji = clean_inline_ws(&r.emoji);
                                if !r.emoji.is_empty() {
                                    msg.reactions.push(r);
                                }
                            }
                        }
                    }
                    continue;
                }

                if tag.name.eq_ignore_ascii_case(b"div") {
                    if let Some(popped) = div_stack.pop() {
                        match popped {
                            DivKind::FromName => {
                                if in_forwarded {
                                    let name = clean_inline_ws(&cur_fwd_author_buf);
                                    if !name.is_empty() {
                                        if let Some(fwd) = msg.forwarded.as_mut() {
                                            fwd.author = Some(name);
                                        }
                                    }
                                    cur_fwd_author_buf.clear();
                                } else {
                                    let name = clean_inline_ws(&cur_author_buf);
                                    if !name.is_empty() {
                                        msg.author = Some(name);
                                    }
                                    cur_author_buf.clear();
                                }
                            }
                            DivKind::Media => {
                                if let Some(mut item) = cur_media.take() {
                                    item.title = clean_inline_ws(&item.title);
                                    item.status = clean_inline_ws(&item.status);
                                    item.desc = clean_inline_ws(&item.desc);
                                    if in_forwarded {
                                        if let Some(fwd) = msg.forwarded.as_mut() {
                                            push_unique_media(&mut fwd.media, item);
                                        }
                                    } else {
                                        push_unique_media(&mut msg.media, item);
                                    }
                                }
                            }
                            DivKind::MsgRoot => {
                                if let Some(mut finished) = cur.take() {
                                    finished.text = clean_multiline_text(&finished.text);
                                    if let Some(fwd) = finished.forwarded.as_mut() {
                                        fwd.text = clean_multiline_text(&fwd.text);
                                    }
                                    // Отрицательные ID (message-1, message-2) — разделители дат, пропускаем
                                    let is_date_divider =
                                        finished.is_service && finished.id.is_some_and(|id| id < 0);
                                    if !is_date_divider {
                                        messages.push(finished);
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }

            Token::String(bytes) => {
                let Some(msg) = cur.as_mut() else {
                    continue;
                };
                let text = String::from_utf8_lossy(&bytes);
                let in_forwarded = div_stack.contains(&DivKind::ForwardedBody);

                if span_stack.last() == Some(&SpanKind::Emoji) {
                    if let Some(r) = cur_reaction.as_mut() {
                        push_html_text(&mut r.emoji, &text);
                    }
                    continue;
                }
                if span_stack.contains(&SpanKind::ForwardedDate)
                    || span_stack.contains(&SpanKind::Reactions)
                {
                    continue;
                }

                if let Some(link) = cur_link.as_mut() {
                    push_html_text(&mut link.label, &text);
                    continue;
                }

                match div_stack.last().copied() {
                    Some(DivKind::ServiceBody) => {
                        if let Some(target_id) = cur_service_link_id {
                            if is_service_link_placeholder(&text) {
                                msg.text.push_str(&format!("#{target_id}"));
                                cur_service_link_id = None;
                                continue;
                            }
                        }
                        push_html_text(&mut msg.text, &text);
                    }
                    Some(DivKind::FromName) => {
                        if in_forwarded {
                            push_html_text(&mut cur_fwd_author_buf, &text);
                        } else {
                            push_html_text(&mut cur_author_buf, &text);
                        }
                    }
                    Some(DivKind::MediaTitle) => {
                        if let Some(m) = cur_media.as_mut() {
                            push_html_text(&mut m.title, &text);
                        }
                    }
                    Some(DivKind::MediaDesc) => {
                        if let Some(m) = cur_media.as_mut() {
                            push_html_text(&mut m.desc, &text);
                        }
                    }
                    Some(DivKind::MediaStatus) => {
                        if let Some(m) = cur_media.as_mut() {
                            push_html_text(&mut m.status, &text);
                        }
                    }
                    Some(DivKind::Text) => {
                        if in_forwarded {
                            if let Some(fwd) = msg.forwarded.as_mut() {
                                push_html_text(&mut fwd.text, &text);
                            }
                        } else {
                            push_html_text(&mut msg.text, &text);
                        }
                    }
                    _ => {}
                }
            }

            _ => {}
        }
    }

    messages
}

fn natural_cmp(a: &str, b: &str) -> Ordering {
    let ab = a.as_bytes();
    let bb = b.as_bytes();
    let (mut i, mut j) = (0usize, 0usize);

    while i < ab.len() && j < bb.len() {
        if ab[i].is_ascii_digit() && bb[j].is_ascii_digit() {
            let i_start = i;
            let j_start = j;
            while i < ab.len() && ab[i].is_ascii_digit() {
                i += 1;
            }
            while j < bb.len() && bb[j].is_ascii_digit() {
                j += 1;
            }
            let na = &ab[i_start..i];
            let nb = &bb[j_start..j];
            let na_trim = trim_leading_zeros(na);
            let nb_trim = trim_leading_zeros(nb);
            match na_trim.len().cmp(&nb_trim.len()) {
                Ordering::Equal => match na_trim.cmp(nb_trim) {
                    Ordering::Equal => match na.len().cmp(&nb.len()) {
                        Ordering::Equal => continue,
                        ord => return ord,
                    },
                    ord => return ord,
                },
                ord => return ord,
            }
        } else {
            let ca = ab[i].to_ascii_lowercase();
            let cb = bb[j].to_ascii_lowercase();
            if ca != cb {
                return ca.cmp(&cb);
            }
            i += 1;
            j += 1;
        }
    }
    ab.len().cmp(&bb.len())
}

fn trim_leading_zeros(s: &[u8]) -> &[u8] {
    let idx = s.iter().position(|&c| c != b'0').unwrap_or(s.len());
    &s[idx..]
}

fn file_name_cmp(a: &Path, b: &Path) -> Ordering {
    let na = a.file_name().and_then(|s| s.to_str()).unwrap_or("");
    let nb = b.file_name().and_then(|s| s.to_str()).unwrap_or("");
    natural_cmp(na, nb).then_with(|| a.as_os_str().cmp(b.as_os_str()))
}

fn build_snippet(m: &Message) -> String {
    let raw = if !m.text.is_empty() {
        m.text.clone()
    } else if !m.media.is_empty() {
        m.media
            .iter()
            .map(MediaItem::format_label)
            .collect::<Vec<_>>()
            .join(" ")
    } else if let Some(fwd) = &m.forwarded {
        if !fwd.text.is_empty() {
            format!("[Переслано] {}", fwd.text)
        } else if !fwd.media.is_empty() {
            format!(
                "[Переслано] {}",
                fwd.media
                    .iter()
                    .map(MediaItem::format_label)
                    .collect::<Vec<_>>()
                    .join(" ")
            )
        } else {
            "[Пересланное сообщение]".to_string()
        }
    } else {
        String::new()
    };

    let flat = clean_inline_ws(&raw);
    let mut chars = flat.chars();
    let taken: String = chars.by_ref().take(REPLY_SNIPPET_CHARS).collect();
    if chars.next().is_some() {
        format!("{taken}…")
    } else {
        taken
    }
}

fn format_reactions(reactions: &[Reaction]) -> String {
    if reactions.is_empty() {
        return String::new();
    }
    let parts: Vec<String> = reactions
        .iter()
        .map(|r| {
            if r.authors.is_empty() {
                r.emoji.clone()
            } else {
                format!("{} ({})", r.emoji, r.authors.join(", "))
            }
        })
        .collect();
    format!("[Реакции: {}]", parts.join("; "))
}

fn process_files(paths: &[PathBuf]) -> Result<Vec<Message>, String> {
    let mut sorted = paths.to_vec();
    sorted.sort_by(|a, b| file_name_cmp(a, b));
    sorted.dedup();

    let parsed: Vec<(PathBuf, Result<Vec<Message>, String>)> = sorted
        .par_iter()
        .enumerate()
        .map(|(file_idx, path)| match fs::read(path) {
            Ok(bytes) => {
                let html = String::from_utf8_lossy(&bytes);
                (path.clone(), Ok(parse_html(&html, file_idx)))
            }
            Err(err) => (path.clone(), Err(err.to_string())),
        })
        .collect();

    let mut errors = Vec::new();
    let mut all = Vec::new();

    for (path, res) in parsed {
        match res {
            Ok(msgs) => all.extend(msgs),
            Err(err) => errors.push(format!("{}: {err}", path.display())),
        }
    }

    if !errors.is_empty() {
        return Err(format!("Не удалось прочитать файлы:\n{}", errors.join("\n")));
    }

    // Последовательная сшивка: author (в т.ч. на стыке файлов),
    // forwarded author для joined-пересылок, дата для сообщений без даты, дедупликация.
    let mut last_author = String::new();
    let mut last_fwd_author: Option<String> = None;
    let mut last_ts: Option<u64> = None;
    let mut last_date_display = String::new();
    let mut seen_ids: FxHashSet<i64> = FxHashSet::default();
    let mut unique = Vec::with_capacity(all.len());

    for mut m in all {
        if let Some(id) = m.id {
            if !seen_ids.insert(id) {
                continue;
            }
        }

        if m.is_service {
            if m.author.is_none() {
                m.author = Some("System".to_string());
            }
            if m.sort_ts.is_none() {
                m.sort_ts = last_ts;
                m.date_display = last_date_display.clone();
                m.inferred_date = !last_date_display.is_empty();
            } else {
                last_ts = m.sort_ts;
                last_date_display = m.date_display.clone();
            }
            last_fwd_author = None;
            if !m.text.is_empty() {
                unique.push(m);
            }
            continue;
        }

        if let Some(ref a) = m.author {
            last_author = a.clone();
            last_fwd_author = None;
        } else if !last_author.is_empty() {
            m.author = Some(last_author.clone());
        } else {
            m.author = Some("Unknown".to_string());
        }

        if let Some(fwd) = m.forwarded.as_mut() {
            if let Some(ref fa) = fwd.author {
                last_fwd_author = Some(fa.clone());
            } else if m.is_joined {
                if let Some(ref prev_fa) = last_fwd_author {
                    fwd.author = Some(prev_fa.clone());
                }
            }
        } else {
            last_fwd_author = None;
        }

        if m.sort_ts.is_none() {
            m.sort_ts = last_ts;
            m.date_display = last_date_display.clone();
            m.inferred_date = !last_date_display.is_empty();
        } else {
            last_ts = m.sort_ts;
            last_date_display = m.date_display.clone();
        }

        let has_content = !m.text.is_empty() || !m.media.is_empty() || m.forwarded.is_some();
        if has_content {
            unique.push(m);
        }
    }

    // Стабильная сортировка сохраняет точный порядок в пределах одной секунды
    unique.sort_by_key(|m| (m.sort_ts.unwrap_or(0), m.file_idx, m.msg_idx));

    Ok(unique)
}

fn format_messages(messages: &[Message], out: &mut impl Write) -> io::Result<()> {
    let mut index: FxHashMap<i64, (&str, String)> =
        FxHashMap::with_capacity_and_hasher(messages.len(), Default::default());
    for m in messages {
        if let Some(id) = m.id {
            let author = m.author.as_deref().unwrap_or("Unknown");
            index.insert(id, (author, build_snippet(m)));
        }
    }

    for m in messages {
        let id_str = match m.id {
            Some(id) => format!("#{id}"),
            None => "#?".to_string(),
        };
        let ts_str = if m.date_display.is_empty() {
            "??.??.???? ??:??:??".to_string()
        } else if m.inferred_date {
            format!("~{}", m.date_display)
        } else {
            m.date_display.clone()
        };
        let author = m.author.as_deref().unwrap_or("Unknown");

        let reply_str = match m.reply_to_id {
            Some(rid) => match index.get(&rid) {
                Some((r_author, snippet)) if !snippet.is_empty() => {
                    format!(" (↪ #{rid} {r_author}: «{snippet}»)")
                }
                Some((r_author, _)) => format!(" (↪ #{rid} {r_author})"),
                None => format!(" (↪ #{rid})"),
            },
            None => String::new(),
        };

        let react_str = format_reactions(&m.reactions);

        let mut inline_parts: Vec<String> = Vec::new();
        for item in &m.media {
            inline_parts.push(item.format_label());
        }

        let is_multiline = m.text.contains('\n') || m.forwarded.is_some();

        if !is_multiline {
            if !m.text.is_empty() {
                inline_parts.push(m.text.clone());
            }
            if !react_str.is_empty() {
                inline_parts.push(react_str);
            }
            writeln!(
                out,
                "{id_str} [{ts_str}] {author}{reply_str}: {}",
                inline_parts.join(" ")
            )?;
        } else {
            if inline_parts.is_empty() {
                writeln!(out, "{id_str} [{ts_str}] {author}{reply_str}:")?;
            } else {
                writeln!(
                    out,
                    "{id_str} [{ts_str}] {author}{reply_str}: {}",
                    inline_parts.join(" ")
                )?;
            }

            if let Some(fwd) = &m.forwarded {
                match (&fwd.author, fwd.date.is_empty()) {
                    (Some(fa), false) => writeln!(out, "  [Переслано от: {fa} | {}]", fwd.date)?,
                    (Some(fa), true) => writeln!(out, "  [Переслано от: {fa}]")?,
                    (None, false) => writeln!(out, "  [Переслано | {}]", fwd.date)?,
                    (None, true) => writeln!(out, "  [Переслано]")?,
                }
                if !fwd.media.is_empty() {
                    let labels: Vec<String> =
                        fwd.media.iter().map(MediaItem::format_label).collect();
                    writeln!(out, "  {}", labels.join(" "))?;
                }
                if !fwd.text.is_empty() {
                    for line in fwd.text.split('\n') {
                        if line.is_empty() {
                            writeln!(out)?;
                        } else {
                            writeln!(out, "  {line}")?;
                        }
                    }
                }
            }

            if !m.text.is_empty() {
                for line in m.text.split('\n') {
                    if line.is_empty() {
                        writeln!(out)?;
                    } else {
                        writeln!(out, "  {line}")?;
                    }
                }
            }

            if !react_str.is_empty() {
                writeln!(out, "  {react_str}")?;
            }
        }
    }

    Ok(())
}

fn is_html_file(p: &Path) -> bool {
    p.extension()
        .and_then(|e| e.to_str())
        .is_some_and(|e| e.eq_ignore_ascii_case("html") || e.eq_ignore_ascii_case("htm"))
}

fn default_output_path(files: &[PathBuf]) -> PathBuf {
    let mut sorted = files.to_vec();
    sorted.sort_by(|a, b| file_name_cmp(a, b));
    if let Some(parent) = sorted.first().and_then(|p| p.parent()) {
        if !parent.as_os_str().is_empty() {
            return parent.join(DEFAULT_OUTPUT);
        }
    }
    PathBuf::from(DEFAULT_OUTPUT)
}

fn parse_args<I, S>(raw_args: I) -> Result<Action, String>
where
    I: IntoIterator<Item = S>,
    S: AsRef<std::ffi::OsStr>,
{
    let mut args = raw_args.into_iter().peekable();
    if args.peek().is_none() {
        return Ok(Action::SetupMenuDialog);
    }

    let mut files: Vec<PathBuf> = Vec::new();
    let mut out_path: Option<PathBuf> = None;
    let mut from_shell = false;

    while let Some(arg) = args.next() {
        let os = arg.as_ref();
        let s = os.to_string_lossy();
        match s.as_ref() {
            "--no-pause" | "--quiet" => {}
            "--shell" => from_shell = true,
            "--install-menu" => return Ok(Action::InstallMenu),
            "--uninstall-menu" => return Ok(Action::UninstallMenu),
            "-o" | "--out" => {
                let Some(next) = args.next() else {
                    return Err(format!("После {s} нужно указать путь к выходному файлу."));
                };
                out_path = Some(PathBuf::from(next.as_ref()));
            }
            _ if s.starts_with('-') => {
                return Err(format!("Неизвестный параметр: {s}"));
            }
            _ => {
                let p = PathBuf::from(os);
                if !is_html_file(&p) {
                    return Err(format!(
                        "Поддерживаются только .html и .htm файлы: {}",
                        p.display()
                    ));
                }
                files.push(p);
            }
        }
    }

    if files.is_empty() {
        return Err("Не передано ни одного HTML-файла.".to_string());
    }

    Ok(Action::Convert {
        files,
        out_path,
        from_shell,
    })
}

fn convert_and_write(files: &[PathBuf], out_path: Option<&Path>) -> Result<(), String> {
    if files.is_empty() {
        return Err("Список входных файлов пуст.".to_string());
    }
    for p in files {
        if !p.exists() {
            return Err(format!("Файл не найден: {}", p.display()));
        }
    }

    let messages = process_files(files)?;
    if messages.is_empty() {
        return Err(
            "В выбранных HTML-файлах не найдено сообщений Telegram (проверьте формат экспорта)."
                .to_string(),
        );
    }

    let target = out_path
        .map(Path::to_path_buf)
        .unwrap_or_else(|| default_output_path(files));

    let file = File::create(&target)
        .map_err(|e| format!("Не удалось создать {}: {e}", target.display()))?;
    let mut writer = BufWriter::with_capacity(256 * 1024, file);
    format_messages(&messages, &mut writer)
        .map_err(|e| format!("Ошибка записи в {}: {e}", target.display()))?;
    writer
        .flush()
        .map_err(|e| format!("Ошибка сброса буфера для {}: {e}", target.display()))?;

    Ok(())
}

#[cfg(windows)]
mod platform {
    use super::*;
    use std::ffi::c_void;
    use std::sync::atomic::{AtomicBool, Ordering as AtomicOrdering};
    use std::sync::{mpsc, Arc};
    use std::thread;
    use std::time::Duration;

    const HKEY_CURRENT_USER: isize = 0x8000_0001_u32 as i32 as isize;
    const KEY_READ: u32 = 0x20019;
    const KEY_WRITE: u32 = 0x20006;
    const REG_SZ: u32 = 1;
    const REG_DWORD: u32 = 4;
    const ERROR_SUCCESS: i32 = 0;
    const ERROR_FILE_NOT_FOUND: i32 = 2;

    const MB_OK: u32 = 0x0000_0000;
    const MB_YESNO: u32 = 0x0000_0004;
    const MB_ICONERROR: u32 = 0x0000_0010;
    const MB_ICONQUESTION: u32 = 0x0000_0020;
    const MB_ICONINFORMATION: u32 = 0x0000_0040;
    const IDYES: i32 = 6;

    const INVALID_HANDLE_VALUE: isize = -1;
    const ERROR_ALREADY_EXISTS: u32 = 183;
    const ERROR_PIPE_BUSY: u32 = 231;
    const ERROR_PIPE_CONNECTED: u32 = 535;
    const PIPE_ACCESS_DUPLEX: u32 = 0x0000_0003;
    const PIPE_TYPE_BYTE: u32 = 0x0000_0000;
    const PIPE_READMODE_BYTE: u32 = 0x0000_0000;
    const PIPE_WAIT: u32 = 0x0000_0000;
    const PIPE_UNLIMITED_INSTANCES: u32 = 255;
    const GENERIC_READ: u32 = 0x8000_0000;
    const GENERIC_WRITE: u32 = 0x4000_0000;
    const OPEN_EXISTING: u32 = 3;
    const WAIT_OBJECT_0: u32 = 0;
    const WAIT_ABANDONED: u32 = 0x0000_0080;
    const INFINITE: u32 = 0xFFFF_FFFF;

    const MUTEX_NAME: &str = "Local\\tg_html2txt_shell_batch_v2";
    const PIPE_NAME: &str = "\\\\.\\pipe\\tg_html2txt_shell_batch_v2";
    const BATCH_IDLE_MS: u64 = 1500;
    const ACK_OK: u8 = b'K';
    const ACK_RETRY: u8 = b'R';

    const VERB_KEYS: [&str; 2] = [
        "Software\\Classes\\SystemFileAssociations\\.html\\shell\\tg_html2txt",
        "Software\\Classes\\SystemFileAssociations\\.htm\\shell\\tg_html2txt",
    ];
    const EXPLORER_KEY: &str = "Software\\Microsoft\\Windows\\CurrentVersion\\Explorer";
    const MENU_LABEL: &str = "Конвертировать в TG_Messages.txt";

    #[link(name = "user32")]
    unsafe extern "system" {
        fn MessageBoxW(hwnd: isize, text: *const u16, caption: *const u16, utype: u32) -> i32;
    }

    #[link(name = "advapi32")]
    unsafe extern "system" {
        fn RegOpenKeyExW(
            hkey: isize,
            subkey: *const u16,
            options: u32,
            sam: u32,
            result: *mut isize,
        ) -> i32;
        fn RegCreateKeyExW(
            hkey: isize,
            subkey: *const u16,
            reserved: u32,
            class: *const u16,
            options: u32,
            sam: u32,
            sec: *const c_void,
            result: *mut isize,
            disp: *mut u32,
        ) -> i32;
        fn RegSetValueExW(
            hkey: isize,
            value_name: *const u16,
            reserved: u32,
            dw_type: u32,
            data: *const u8,
            cb_data: u32,
        ) -> i32;
        fn RegQueryValueExW(
            hkey: isize,
            value_name: *const u16,
            reserved: *const u32,
            dw_type: *mut u32,
            data: *mut u8,
            cb_data: *mut u32,
        ) -> i32;
        fn RegDeleteTreeW(hkey: isize, subkey: *const u16) -> i32;
        fn RegCloseKey(hkey: isize) -> i32;
    }

    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn CreateMutexW(sec: *const c_void, initial_owner: i32, name: *const u16) -> isize;
        fn WaitForSingleObject(handle: isize, ms: u32) -> u32;
        fn ReleaseMutex(handle: isize) -> i32;
        fn GetLastError() -> u32;
        fn CloseHandle(handle: isize) -> i32;
        fn CreateNamedPipeW(
            name: *const u16,
            open_mode: u32,
            pipe_mode: u32,
            max_instances: u32,
            out_buf: u32,
            in_buf: u32,
            default_timeout: u32,
            sec: *const c_void,
        ) -> isize;
        fn ConnectNamedPipe(pipe: isize, overlapped: *mut c_void) -> i32;
        fn DisconnectNamedPipe(pipe: isize) -> i32;
        fn CreateFileW(
            name: *const u16,
            access: u32,
            share: u32,
            sec: *const c_void,
            disp: u32,
            flags: u32,
            template: isize,
        ) -> isize;
        fn WaitNamedPipeW(name: *const u16, timeout: u32) -> i32;
        fn ReadFile(
            file: isize,
            buf: *mut u8,
            to_read: u32,
            read: *mut u32,
            overlapped: *mut c_void,
        ) -> i32;
        fn WriteFile(
            file: isize,
            buf: *const u8,
            to_write: u32,
            written: *mut u32,
            overlapped: *mut c_void,
        ) -> i32;
        fn FlushFileBuffers(file: isize) -> i32;
    }

    fn to_wide(s: &str) -> Vec<u16> {
        s.encode_utf16().chain(std::iter::once(0)).collect()
    }

    struct HandleGuard(isize);
    impl Drop for HandleGuard {
        fn drop(&mut self) {
            if self.0 != 0 && self.0 != INVALID_HANDLE_VALUE {
                unsafe {
                    CloseHandle(self.0);
                }
            }
        }
    }

    struct MutexLockGuard {
        handle: isize,
        owned: bool,
    }
    impl Drop for MutexLockGuard {
        fn drop(&mut self) {
            if self.owned {
                unsafe {
                    ReleaseMutex(self.handle);
                }
            }
            if self.handle != 0 && self.handle != INVALID_HANDLE_VALUE {
                unsafe {
                    CloseHandle(self.handle);
                }
            }
        }
    }

    struct RegKeyGuard(isize);
    impl Drop for RegKeyGuard {
        fn drop(&mut self) {
            if self.0 != 0 {
                unsafe {
                    RegCloseKey(self.0);
                }
            }
        }
    }

    pub fn show_error(msg: &str) {
        let text = to_wide(msg);
        let title = to_wide("tg_html2txt — Ошибка");
        unsafe {
            MessageBoxW(0, text.as_ptr(), title.as_ptr(), MB_OK | MB_ICONERROR);
        }
    }

    fn show_info(msg: &str) {
        let text = to_wide(msg);
        let title = to_wide("tg_html2txt");
        unsafe {
            MessageBoxW(0, text.as_ptr(), title.as_ptr(), MB_OK | MB_ICONINFORMATION);
        }
    }

    fn ask_yes_no(msg: &str) -> bool {
        let text = to_wide(msg);
        let title = to_wide("tg_html2txt — Настройка контекстного меню");
        let res =
            unsafe { MessageBoxW(0, text.as_ptr(), title.as_ptr(), MB_YESNO | MB_ICONQUESTION) };
        res == IDYES
    }

    fn reg_set_sz(hkey: isize, name: Option<&str>, value: &str) -> Result<(), String> {
        let name_w = name.map(to_wide);
        let name_ptr = name_w.as_ref().map_or(std::ptr::null(), |v| v.as_ptr());
        let val_w = to_wide(value);
        let bytes = (val_w.len() * 2) as u32;
        let rc = unsafe {
            RegSetValueExW(
                hkey,
                name_ptr,
                0,
                REG_SZ,
                val_w.as_ptr() as *const u8,
                bytes,
            )
        };
        if rc != ERROR_SUCCESS {
            return Err(format!("Ошибка записи в реестр (код {rc})."));
        }
        Ok(())
    }

    fn reg_create_key(subkey: &str) -> Result<RegKeyGuard, String> {
        let sub_w = to_wide(subkey);
        let mut hkey: isize = 0;
        let rc = unsafe {
            RegCreateKeyExW(
                HKEY_CURRENT_USER,
                sub_w.as_ptr(),
                0,
                std::ptr::null(),
                0,
                KEY_WRITE,
                std::ptr::null(),
                &mut hkey,
                std::ptr::null_mut(),
            )
        };
        if rc != ERROR_SUCCESS {
            return Err(format!(
                "Не удалось открыть/создать ключ реестра {subkey} (код {rc})."
            ));
        }
        Ok(RegKeyGuard(hkey))
    }

    fn is_menu_installed() -> bool {
        let sub_w = to_wide(VERB_KEYS[0]);
        let mut hkey: isize = 0;
        let rc =
            unsafe { RegOpenKeyExW(HKEY_CURRENT_USER, sub_w.as_ptr(), 0, KEY_READ, &mut hkey) };
        if rc == ERROR_SUCCESS {
            let _guard = RegKeyGuard(hkey);
            true
        } else {
            false
        }
    }

    fn ensure_multi_select_limit() -> Result<(), String> {
        let exp_w = to_wide(EXPLORER_KEY);
        let val_w = to_wide("MultipleInvokePromptMinimum");
        let mut hkey: isize = 0;
        let rc = unsafe {
            RegCreateKeyExW(
                HKEY_CURRENT_USER,
                exp_w.as_ptr(),
                0,
                std::ptr::null(),
                0,
                KEY_READ | KEY_WRITE,
                std::ptr::null(),
                &mut hkey,
                std::ptr::null_mut(),
            )
        };
        if rc != ERROR_SUCCESS {
            return Err(format!(
                "Не удалось открыть настройки Explorer (код {rc})."
            ));
        }
        let _guard = RegKeyGuard(hkey);

        let mut current: u32 = 0;
        let mut size: u32 = 4;
        let mut ty: u32 = 0;
        let qrc = unsafe {
            RegQueryValueExW(
                hkey,
                val_w.as_ptr(),
                std::ptr::null(),
                &mut ty,
                &mut current as *mut u32 as *mut u8,
                &mut size,
            )
        };

        if qrc != ERROR_SUCCESS || ty != REG_DWORD || current < 10_000 {
            let new_val: u32 = 10_000;
            let src = unsafe {
                RegSetValueExW(
                    hkey,
                    val_w.as_ptr(),
                    0,
                    REG_DWORD,
                    &new_val as *const u32 as *const u8,
                    4,
                )
            };
            if src != ERROR_SUCCESS {
                return Err(format!(
                    "Не удалось обновить MultipleInvokePromptMinimum (код {src})."
                ));
            }
        }
        Ok(())
    }

    pub fn install_menu() -> Result<(), String> {
        let exe = env::current_exe()
            .map_err(|e| format!("Не удалось определить путь к .exe: {e}"))?;
        let exe_str = exe.to_string_lossy();
        let icon_val = format!("\"{exe_str}\",0");
        let cmd_val = format!("\"{exe_str}\" --shell \"%1\"");

        for verb_key in VERB_KEYS {
            let verb_h = reg_create_key(verb_key)?;
            reg_set_sz(verb_h.0, None, MENU_LABEL)?;
            reg_set_sz(verb_h.0, Some("Icon"), &icon_val)?;
            reg_set_sz(verb_h.0, Some("MultiSelectModel"), "Player")?;

            let cmd_key = format!("{verb_key}\\command");
            let cmd_h = reg_create_key(&cmd_key)?;
            reg_set_sz(cmd_h.0, None, &cmd_val)?;
        }

        ensure_multi_select_limit()?;
        Ok(())
    }

    pub fn uninstall_menu() -> Result<(), String> {
        for verb_key in VERB_KEYS {
            let sub_w = to_wide(verb_key);
            let rc = unsafe { RegDeleteTreeW(HKEY_CURRENT_USER, sub_w.as_ptr()) };
            if rc != ERROR_SUCCESS && rc != ERROR_FILE_NOT_FOUND {
                return Err(format!("Не удалось удалить ключ {verb_key} (код {rc})."));
            }
        }
        Ok(())
    }

    pub fn run_setup_dialog() -> Result<(), String> {
        if is_menu_installed() {
            if ask_yes_no(
                "Пункт «Конвертировать в TG_Messages.txt» уже добавлен в контекстное меню (.html / .htm).\n\nУдалить его?",
            ) {
                uninstall_menu()?;
                show_info("Пункт удалён из контекстного меню.");
            }
        } else if ask_yes_no(
            "Добавить пункт «Конвертировать в TG_Messages.txt» в контекстное меню Windows для .html и .htm файлов?\n\nМожно будет выделять от 1 до сотен файлов, нажимать ПКМ и получать TG_Messages.txt рядом с ними.",
        ) {
            install_menu()?;
            show_info(
                "Готово! Пункт добавлен в контекстное меню.\n\nВыделите один или несколько .html/.htm файлов, нажмите ПКМ (на Windows 11 — «Показать дополнительные параметры», если не видно сразу) и выберите «Конвертировать в TG_Messages.txt».",
            );
        }
        Ok(())
    }

    fn write_all_pipe(handle: isize, data: &[u8]) -> bool {
        let mut offset = 0usize;
        while offset < data.len() {
            let mut written: u32 = 0;
            let ok = unsafe {
                WriteFile(
                    handle,
                    data[offset..].as_ptr(),
                    (data.len() - offset) as u32,
                    &mut written,
                    std::ptr::null_mut(),
                )
            };
            if ok == 0 || written == 0 {
                return false;
            }
            offset += written as usize;
        }
        unsafe {
            FlushFileBuffers(handle);
        }
        true
    }

    fn read_exact_pipe(handle: isize, buf: &mut [u8]) -> bool {
        let mut offset = 0usize;
        while offset < buf.len() {
            let mut read: u32 = 0;
            let ok = unsafe {
                ReadFile(
                    handle,
                    buf[offset..].as_mut_ptr(),
                    (buf.len() - offset) as u32,
                    &mut read,
                    std::ptr::null_mut(),
                )
            };
            if ok == 0 || read == 0 {
                return false;
            }
            offset += read as usize;
        }
        true
    }

    enum SendOutcome {
        Accepted,
        RetryLater,
        NoServer,
    }

    fn send_paths_to_existing_pipe(paths: &[PathBuf]) -> SendOutcome {
        let pipe_w = to_wide(PIPE_NAME);
        let mut payload = String::new();
        for p in paths {
            payload.push_str(&p.to_string_lossy());
            payload.push('\n');
        }
        let body = payload.as_bytes();
        let len_bytes = (body.len() as u32).to_le_bytes();

        for _ in 0..80 {
            let handle = unsafe {
                CreateFileW(
                    pipe_w.as_ptr(),
                    GENERIC_READ | GENERIC_WRITE,
                    0,
                    std::ptr::null(),
                    OPEN_EXISTING,
                    0,
                    0,
                )
            };
            if handle != INVALID_HANDLE_VALUE {
                let _guard = HandleGuard(handle);
                if !write_all_pipe(handle, &len_bytes) || !write_all_pipe(handle, body) {
                    thread::sleep(Duration::from_millis(10));
                    continue;
                }
                let mut ack = [0u8; 1];
                if read_exact_pipe(handle, &mut ack) {
                    if ack[0] == ACK_OK {
                        return SendOutcome::Accepted;
                    }
                    return SendOutcome::RetryLater;
                }
                return SendOutcome::RetryLater;
            }

            let err = unsafe { GetLastError() };
            if err == ERROR_PIPE_BUSY {
                unsafe {
                    WaitNamedPipeW(pipe_w.as_ptr(), 150);
                }
            } else {
                return SendOutcome::NoServer;
            }
        }
        SendOutcome::RetryLater
    }

    fn wake_pipe_server() {
        let pipe_w = to_wide(PIPE_NAME);
        let handle = unsafe {
            CreateFileW(
                pipe_w.as_ptr(),
                GENERIC_READ | GENERIC_WRITE,
                0,
                std::ptr::null(),
                OPEN_EXISTING,
                0,
                0,
            )
        };
        if handle != INVALID_HANDLE_VALUE {
            let _guard = HandleGuard(handle);
            let zero = 0u32.to_le_bytes();
            let _ = write_all_pipe(handle, &zero);
            let mut ack = [0u8; 1];
            let _ = read_exact_pipe(handle, &mut ack);
        }
    }

    /// Собирает файлы от всех параллельно запущенных Explorer-процессов в одну пачку.
    /// Гарантия без потерь: клиент ждёт явный ACK ('K') от лидера;
    /// при переходе лидера к записи клиент получает 'R', ждёт освобождения мьютекса
    /// и не теряет свои файлы.
    pub fn run_shell_batch(initial_files: Vec<PathBuf>) -> Result<(), String> {
        let mutex_w = to_wide(MUTEX_NAME);

        loop {
            let mutex = unsafe { CreateMutexW(std::ptr::null(), 0, mutex_w.as_ptr()) };
            if mutex == 0 {
                return convert_and_write(&initial_files, None);
            }

            let wait = unsafe { WaitForSingleObject(mutex, 0) };
            if wait != WAIT_OBJECT_0 && wait != WAIT_ABANDONED {
                unsafe {
                    CloseHandle(mutex);
                }
                match send_paths_to_existing_pipe(&initial_files) {
                    SendOutcome::Accepted => return Ok(()),
                    SendOutcome::RetryLater | SendOutcome::NoServer => {
                        // Лидер уже перешёл к записи или завершается — ждём мьютекс
                        let wait_mutex = unsafe { CreateMutexW(std::ptr::null(), 0, mutex_w.as_ptr()) };
                        if wait_mutex != 0 {
                            let w2 = unsafe { WaitForSingleObject(wait_mutex, INFINITE) };
                            if w2 == WAIT_OBJECT_0 || w2 == WAIT_ABANDONED {
                                unsafe {
                                    ReleaseMutex(wait_mutex);
                                }
                            }
                            unsafe {
                                CloseHandle(wait_mutex);
                            }
                        }
                        continue;
                    }
                }
            }

            let _mutex_guard = MutexLockGuard {
                handle: mutex,
                owned: true,
            };

            let pipe_w = to_wide(PIPE_NAME);
            let pipe = unsafe {
                CreateNamedPipeW(
                    pipe_w.as_ptr(),
                    PIPE_ACCESS_DUPLEX,
                    PIPE_TYPE_BYTE | PIPE_READMODE_BYTE | PIPE_WAIT,
                    PIPE_UNLIMITED_INSTANCES,
                    4096,
                    64 * 1024,
                    0,
                    std::ptr::null(),
                )
            };
            if pipe == INVALID_HANDLE_VALUE {
                return convert_and_write(&initial_files, None);
            }

            let (tx, rx) = mpsc::channel::<PathBuf>();
            let accepting = Arc::new(AtomicBool::new(true));
            let accepting_srv = Arc::clone(&accepting);

            let listener = thread::spawn(move || {
                let _pipe_guard = HandleGuard(pipe);
                loop {
                    let connected = unsafe { ConnectNamedPipe(pipe, std::ptr::null_mut()) } != 0
                        || unsafe { GetLastError() } == ERROR_PIPE_CONNECTED;
                    if !connected {
                        break;
                    }

                    let mut len_buf = [0u8; 4];
                    if read_exact_pipe(pipe, &mut len_buf) {
                        let len = u32::from_le_bytes(len_buf) as usize;
                        if len == 0 {
                            let _ = write_all_pipe(pipe, &[ACK_RETRY]);
                            unsafe {
                                DisconnectNamedPipe(pipe);
                            }
                            if !accepting_srv.load(AtomicOrdering::SeqCst) {
                                break;
                            }
                            continue;
                        }
                        if len <= 4 * 1024 * 1024 {
                            let mut data = vec![0u8; len];
                            if read_exact_pipe(pipe, &mut data) {
                                if accepting_srv.load(AtomicOrdering::SeqCst) {
                                    let text = String::from_utf8_lossy(&data);
                                    for line in text.lines() {
                                        let trimmed = line.trim();
                                        if !trimmed.is_empty() {
                                            let _ = tx.send(PathBuf::from(trimmed));
                                        }
                                    }
                                    let _ = write_all_pipe(pipe, &[ACK_OK]);
                                } else {
                                    let _ = write_all_pipe(pipe, &[ACK_RETRY]);
                                }
                            }
                        }
                    }

                    unsafe {
                        DisconnectNamedPipe(pipe);
                    }
                    if !accepting_srv.load(AtomicOrdering::SeqCst) {
                        break;
                    }
                }
            });

            let mut all_files = initial_files;
            while let Ok(path) = rx.recv_timeout(Duration::from_millis(BATCH_IDLE_MS)) {
                all_files.push(path);
            }

            accepting.store(false, AtomicOrdering::SeqCst);
            wake_pipe_server();
            let _ = listener.join();
            while let Ok(path) = rx.try_recv() {
                all_files.push(path);
            }

            return convert_and_write(&all_files, None);
        }
    }
}

#[cfg(not(windows))]
mod platform {
    use super::*;

    pub fn show_error(msg: &str) {
        eprintln!("Ошибка: {msg}");
    }

    pub fn install_menu() -> Result<(), String> {
        Err("Контекстное меню поддерживается только на Windows.".to_string())
    }

    pub fn uninstall_menu() -> Result<(), String> {
        Err("Контекстное меню поддерживается только на Windows.".to_string())
    }

    pub fn run_setup_dialog() -> Result<(), String> {
        Err("Настройка контекстного меню доступна только на Windows.".to_string())
    }

    pub fn run_shell_batch(initial_files: Vec<PathBuf>) -> Result<(), String> {
        convert_and_write(&initial_files, None)
    }
}

fn run() -> Result<(), String> {
    let action = parse_args(env::args_os().skip(1))?;
    match action {
        Action::SetupMenuDialog => platform::run_setup_dialog(),
        Action::InstallMenu => platform::install_menu(),
        Action::UninstallMenu => platform::uninstall_menu(),
        Action::Convert {
            files,
            out_path,
            from_shell,
        } => {
            if from_shell && out_path.is_none() {
                platform::run_shell_batch(files)
            } else {
                convert_and_write(&files, out_path.as_deref())
            }
        }
    }
}

fn main() {
    if let Err(err) = run() {
        platform::show_error(&err);
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    fn make_temp_dir(name: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = env::temp_dir().join(format!("tg_html2txt_test_{name}_{nanos}"));
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn natural_sort_handles_messages_files() {
        let mut names = vec!["messages10.html", "messages2.html", "messages.html"];
        names.sort_by(|a, b| natural_cmp(a, b));
        assert_eq!(names, vec!["messages.html", "messages2.html", "messages10.html"]);
    }

    #[test]
    fn parses_unexported_media_joined_replies_links_and_reactions() {
        let html = r##"
        <div class="history">
          <div class="message service" id="message-1">
            <div class="body details">26 December 2025</div>
          </div>
          <div class="message default clearfix" id="message129880">
            <div class="body">
              <div class="pull_right date details" title="26.12.2025 22:07:54 UTC+08:00">22:07</div>
              <div class="from_name">Murray Bauman</div>
              <div class="media_wrap clearfix">
                <div class="media clearfix pull_left media_photo">
                  <div class="body">
                    <div class="title bold">Sticker</div>
                    <div class="description">Not included, change data exporting settings to download.</div>
                    <div class="status details">👋, 18.3 KB</div>
                  </div>
                </div>
              </div>
            </div>
          </div>
          <div class="message default clearfix joined" id="message129881">
            <div class="body">
              <div class="pull_right date details" title="26.12.2025 22:08:27 UTC+08:00">22:08</div>
              <div class="text">Привет.<br><br>Второй абзац &quot;тест&quot;</div>
            </div>
          </div>
          <div class="message default clearfix" id="message129883">
            <div class="body">
              <div class="pull_right date details" title="26.12.2025 22:08:44 UTC+08:00">22:08</div>
              <div class="from_name">Энди😸💎🥠 </div>
              <div class="text">А какие есть варианты?</div>
              <span class="reactions">
                <span class="reaction">
                  <span class="emoji">👍</span>
                  <span class="userpics">
                    <div class="userpic"><div class="initials" title="Murray Bauman">MB</div></div>
                  </span>
                </span>
              </span>
            </div>
          </div>
          <div class="message default clearfix" id="message129884">
            <div class="body">
              <div class="pull_right date details" title="26.12.2025 22:09:01 UTC+08:00">22:09</div>
              <div class="from_name">Murray Bauman</div>
              <div class="reply_to details">
                In reply to <a href="#go_to_message129883" onclick="return GoToMessage(129883)">this message</a>
              </div>
              <div class="text">Смотри <a href="https://t.me/KiberAndy_Bot">@KiberAndy_Bot</a> <a href="" onclick="return ShowHashtag(&quot;ok&quot;)">#ok</a></div>
            </div>
          </div>
        </div>
        "##;

        let mut msgs = parse_html(html, 0);
        assert_eq!(msgs.len(), 4);
        let mut last = String::new();
        for m in &mut msgs {
            if let Some(a) = &m.author {
                last = a.clone();
            } else {
                m.author = Some(last.clone());
            }
        }

        let mut out = Vec::new();
        format_messages(&msgs, &mut out).unwrap();
        let text = String::from_utf8(out).unwrap();

        assert!(text.contains("#129880 [26.12.2025 22:07:54] Murray Bauman: [Стикер: 👋, 18.3 KB]"));
        assert!(text.contains("#129881 [26.12.2025 22:08:27] Murray Bauman:\n  Привет.\n\n  Второй абзац \"тест\""));
        assert!(text.contains("#129883 [26.12.2025 22:08:44] Энди😸💎🥠: А какие есть варианты? [Реакции: 👍 (Murray Bauman)]"));
        assert!(text.contains("#129884 [26.12.2025 22:09:01] Murray Bauman (↪ #129883 Энди😸💎🥠: «А какие есть варианты?»): Смотри [@KiberAndy_Bot](https://t.me/KiberAndy_Bot) #ok"));
    }

    #[test]
    fn parses_forwarded_and_service_pin_without_date() {
        let html = r##"
        <div class="history">
          <div class="message default clearfix" id="message130188">
            <div class="body">
              <div class="pull_right date details" title="28.12.2025 23:38:27 UTC+08:00">23:38</div>
              <div class="from_name">Энди😸💎🥠</div>
              <div class="pull_left forwarded userpic_wrap"></div>
              <div class="forwarded body">
                <div class="from_name">
                  Канал <span class="date details" title="27.12.2025 23:52:35 UTC+08:00">27.12.2025 23:52:35</span>
                </div>
                <div class="media_wrap clearfix">
                  <div class="media clearfix pull_left media_file">
                    <div class="body">
                      <div class="title bold">Zapret2Setup.exe</div>
                      <div class="status details">51.1 MB</div>
                    </div>
                  </div>
                </div>
                <div class="text">Скачать <a href="https://example.com">https://example.com</a></div>
              </div>
            </div>
          </div>
          <div class="message service" id="message139278">
            <div class="body details">
              Murray Bauman pinned <a href="#go_to_message130188" onclick="return GoToMessage(130188)">this message</a>
            </div>
          </div>
        </div>
        "##;

        let mut msgs = parse_html(html, 0);
        assert_eq!(msgs.len(), 2);
        msgs[1].author = Some("System".into());
        msgs[1].sort_ts = msgs[0].sort_ts;
        msgs[1].date_display = msgs[0].date_display.clone();
        msgs[1].inferred_date = true;

        let mut out = Vec::new();
        format_messages(&msgs, &mut out).unwrap();
        let text = String::from_utf8(out).unwrap();

        assert!(text.contains("  [Переслано от: Канал | 27.12.2025 23:52:35]"));
        assert!(text.contains("  [Файл: Zapret2Setup.exe (51.1 MB)]"));
        assert!(text.contains("  Скачать https://example.com"));
        assert!(text.contains("#139278 [~28.12.2025 23:38:27] System: Murray Bauman pinned #130188"));
    }

    #[test]
    fn parses_custom_emoji_img_and_russian_service_link() {
        let html = r##"
        <div class="history">
          <div class="message default clearfix" id="message10">
            <div class="body">
              <div class="pull_right date details" title="01.01.2026 12:00:00 UTC+03:00">12:00</div>
              <div class="from_name">User</div>
              <div class="text">Тест</div>
              <span class="reactions">
                <span class="reaction">
                  <span class="emoji"><img src="emoji.webp" alt="🔥"></span>
                </span>
              </span>
            </div>
          </div>
          <div class="message service" id="message11">
            <div class="body details">
              User закрепил <a href="#go_to_message10">это сообщение</a>
            </div>
          </div>
        </div>
        "##;

        let msgs = parse_html(html, 0);
        assert_eq!(msgs.len(), 2);
        assert_eq!(msgs[0].reactions.len(), 1);
        assert_eq!(msgs[0].reactions[0].emoji, "🔥");
        assert_eq!(msgs[1].text, "User закрепил #10");
    }

    #[test]
    fn keeps_message_without_date_instead_of_dropping() {
        let dir = make_temp_dir("no_date");
        let file = dir.join("messages.html");
        fs::write(
            &file,
            r#"<div class="history">
                <div class="message default clearfix" id="message1">
                    <div class="body">
                        <div class="from_name">Alice</div>
                        <div class="text">Сообщение без даты</div>
                    </div>
                </div>
            </div>"#,
        )
        .unwrap();

        let msgs = process_files(&[file]).unwrap();
        assert_eq!(msgs.len(), 1);
        assert_eq!(msgs[0].text, "Сообщение без даты");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn parse_args_and_error_handling() {
        assert_eq!(parse_args(Vec::<&str>::new()), Ok(Action::SetupMenuDialog));
        assert_eq!(parse_args(["--install-menu"]), Ok(Action::InstallMenu));
        assert_eq!(parse_args(["--uninstall-menu"]), Ok(Action::UninstallMenu));
        assert!(parse_args(["--unknown-flag"]).is_err());
        assert!(parse_args(["-o"]).is_err());
        assert!(parse_args(["notes.txt"]).is_err());

        let parsed = parse_args(["--shell", "C:\\chat\\messages2.html", "C:\\chat\\messages.html"])
            .unwrap();
        assert_eq!(
            parsed,
            Action::Convert {
                files: vec![
                    PathBuf::from("C:\\chat\\messages2.html"),
                    PathBuf::from("C:\\chat\\messages.html"),
                ],
                out_path: None,
                from_shell: true,
            }
        );
    }

    #[test]
    fn writes_output_next_to_first_input_file_and_errors_on_missing() {
        let dir = make_temp_dir("output_next");
        let missing = dir.join("missing.html");
        assert!(convert_and_write(&[missing], None).is_err());

        let f1 = dir.join("messages2.html");
        let f2 = dir.join("messages.html");
        fs::write(
            &f2,
            r#"<div class="history"><div class="message default" id="message1"><div class="body"><div class="date" title="01.01.2026 10:00:00">10:00</div><div class="from_name">A</div><div class="text">Первый</div></div></div></div>"#,
        )
        .unwrap();
        fs::write(
            &f1,
            r#"<div class="history"><div class="message default" id="message2"><div class="body"><div class="date" title="01.01.2026 10:01:00">10:01</div><div class="from_name">B</div><div class="text">Второй</div></div></div></div>"#,
        )
        .unwrap();

        convert_and_write(&[f1, f2], None).unwrap();
        let out_file = dir.join(DEFAULT_OUTPUT);
        assert!(out_file.exists());
        let content = fs::read_to_string(&out_file).unwrap();
        assert!(content.contains("Первый"));
        assert!(content.contains("Второй"));
        let _ = fs::remove_dir_all(&dir);
    }
}
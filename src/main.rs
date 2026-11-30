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
                                div_stack.push(DivKind::MsgRoot);
                            }
                        }
                    }
                    continue;
                }

                let msg = cur.as_mut().unwrap();
                let in_forwarded = div_stack.contains(&DivKind::ForwardedBody);
                let in_text = div_stack.last() == Some(&DivKind::Text);
                let in_service_body = div_stack.last() == Some(&DivKind::ServiceBody);
                let in_reply_to = div_stack.last() == Some(&DivKind::ReplyTo);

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
                if cur.is_none() {
                    continue;
                }
                let msg = cur.as_mut().unwrap();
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
                    } else if cur_service_link_id.take().is_some() {
                        // Вместо "this message" уже подставили "#ID" на токене текста/закрытия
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
                                let mut finished = cur.take().unwrap();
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
                            if clean_inline_ws(&text) == "this message" {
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
    natural_cmp(na, nb)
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

fn process_files(paths: &[PathBuf]) -> (Vec<Message>, Vec<(String, Result<usize, String>)>) {
    let mut sorted = paths.to_vec();
    sorted.sort_by(|a, b| file_name_cmp(a, b));

    let parsed: Vec<(String, Result<Vec<Message>, String>)> = sorted
        .par_iter()
        .enumerate()
        .map(|(file_idx, path)| {
            let name = path
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or("unknown.html")
                .to_string();
            match fs::read(path) {
                Ok(bytes) => {
                    let html = String::from_utf8_lossy(&bytes);
                    (name, Ok(parse_html(&html, file_idx)))
                }
                Err(err) => (name, Err(err.to_string())),
            }
        })
        .collect();

    let mut report = Vec::with_capacity(parsed.len());
    let mut all = Vec::new();

    for (name, res) in parsed {
        match res {
            Ok(msgs) => {
                report.push((name, Ok(msgs.len())));
                all.extend(msgs);
            }
            Err(err) => {
                report.push((name, Err(err)));
            }
        }
    }

    // Последовательная сшивка: author (в т.ч. на стыке файлов),
    // forwarded author для joined-пересылок, дата для сервисных без даты, дедупликация.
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
            continue;
        }
        last_ts = m.sort_ts;
        last_date_display = m.date_display.clone();

        let has_content = !m.text.is_empty() || !m.media.is_empty() || m.forwarded.is_some();
        if has_content {
            unique.push(m);
        }
    }

    // Стабильная сортировка сохраняет точный порядок в пределах одной секунды
    unique.sort_by_key(|m| (m.sort_ts.unwrap_or(0), m.file_idx, m.msg_idx));

    (unique, report)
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

fn main() {
    let mut args = env::args_os().skip(1);
    let mut files: Vec<PathBuf> = Vec::new();
    let mut out_path = PathBuf::from(DEFAULT_OUTPUT);
    let mut pause = true;

    while let Some(arg) = args.next() {
        let s = arg.to_string_lossy();
        if s == "--no-pause" {
            pause = false;
        } else if s == "-o" || s == "--out" {
            if let Some(p) = args.next() {
                out_path = PathBuf::from(p);
            } else {
                eprintln!("Ошибка: после {s} нужно указать путь к выходному файлу.");
                std::process::exit(2);
            }
        } else {
            let p = PathBuf::from(&arg);
            if p.extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| e.eq_ignore_ascii_case("html") || e.eq_ignore_ascii_case("htm"))
            {
                files.push(p);
            }
        }
    }

    if files.is_empty() {
        println!(
            "Перетащите HTML-файлы Telegram-экспорта на .exe\n\
             или запустите: tg_html2txt.exe [--no-pause] [-o out.txt] messages*.html"
        );
    } else {
        let (messages, report) = process_files(&files);
        for (name, res) in report {
            match res {
                Ok(n) => println!("  ✓ {name}  (+{n})"),
                Err(e) => println!("  ✗ {name}: {e}"),
            }
        }

        if messages.is_empty() {
            println!("Нет сообщений для записи.");
        } else {
            match File::create(&out_path) {
                Ok(file) => {
                    let mut writer = BufWriter::with_capacity(256 * 1024, file);
                    if let Err(err) = format_messages(&messages, &mut writer) {
                        eprintln!("Ошибка записи: {err}");
                    } else if let Err(err) = writer.flush() {
                        eprintln!("Ошибка сброса буфера: {err}");
                    } else {
                        println!(
                            "\n  Итого: {} сообщений → {}",
                            messages.len(),
                            out_path.display()
                        );
                    }
                }
                Err(err) => eprintln!("Не удалось создать {}: {err}", out_path.display()),
            }
        }
    }

    if pause {
        print!("\nEnter для выхода...");
        let _ = io::stdout().flush();
        let mut buf = String::new();
        let _ = io::stdin().read_line(&mut buf);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
}
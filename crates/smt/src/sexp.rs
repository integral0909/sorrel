//! S-expression reader for SMT-LIB 2.6 input.

use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SExp {
    Symbol(String),
    Keyword(String),
    Numeral(String),
    Decimal(String),
    /// `#x...` literal: the hex digits.
    Hex(String),
    /// `#b...` literal: the binary digits.
    Binary(String),
    Str(String),
    List(Vec<SExp>),
}

impl SExp {
    pub fn as_symbol(&self) -> Option<&str> {
        match self {
            SExp::Symbol(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_list(&self) -> Option<&[SExp]> {
        match self {
            SExp::List(l) => Some(l),
            _ => None,
        }
    }

    pub fn is_symbol(&self, s: &str) -> bool {
        self.as_symbol() == Some(s)
    }
}

impl fmt::Display for SExp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SExp::Symbol(s) => write!(f, "{}", crate::term::quote_symbol(s)),
            SExp::Keyword(s) => write!(f, ":{}", s),
            SExp::Numeral(s) | SExp::Decimal(s) => write!(f, "{}", s),
            SExp::Hex(s) => write!(f, "#x{}", s),
            SExp::Binary(s) => write!(f, "#b{}", s),
            SExp::Str(s) => write!(f, "\"{}\"", s.replace('"', "\"\"")),
            SExp::List(l) => {
                write!(f, "(")?;
                for (i, x) in l.iter().enumerate() {
                    if i > 0 {
                        write!(f, " ")?;
                    }
                    write!(f, "{}", x)?;
                }
                write!(f, ")")
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError {
    pub line: usize,
    pub msg: String,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "line {}: {}", self.line, self.msg)
    }
}

pub struct Reader<'a> {
    src: &'a [u8],
    pos: usize,
    line: usize,
}

fn is_symbol_char(c: u8) -> bool {
    c.is_ascii_alphanumeric() || b"~!@$%^&*_-+=<>.?/".contains(&c)
}

impl<'a> Reader<'a> {
    pub fn new(src: &'a str) -> Reader<'a> {
        Reader {
            src: src.as_bytes(),
            pos: 0,
            line: 1,
        }
    }

    pub fn line(&self) -> usize {
        self.line
    }

    fn err<T>(&self, msg: &str) -> Result<T, ParseError> {
        Err(ParseError {
            line: self.line,
            msg: msg.to_string(),
        })
    }

    fn skip_ws(&mut self) {
        while self.pos < self.src.len() {
            let c = self.src[self.pos];
            if c == b';' {
                while self.pos < self.src.len() && self.src[self.pos] != b'\n' {
                    self.pos += 1;
                }
            } else if c.is_ascii_whitespace() {
                if c == b'\n' {
                    self.line += 1;
                }
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    /// Reads the next top-level expression, or `None` at end of input.
    pub fn next_sexp(&mut self) -> Result<Option<SExp>, ParseError> {
        self.skip_ws();
        if self.pos >= self.src.len() {
            return Ok(None);
        }
        self.read().map(Some)
    }

    fn read(&mut self) -> Result<SExp, ParseError> {
        // Iterative to handle deeply nested input without recursion limits.
        let mut stack: Vec<Vec<SExp>> = Vec::new();
        loop {
            self.skip_ws();
            if self.pos >= self.src.len() {
                return self.err("unexpected end of input");
            }
            let c = self.src[self.pos];
            let atom = match c {
                b'(' => {
                    self.pos += 1;
                    stack.push(Vec::new());
                    continue;
                }
                b')' => {
                    self.pos += 1;
                    let Some(list) = stack.pop() else {
                        return self.err("unexpected ')'");
                    };
                    SExp::List(list)
                }
                _ => self.read_atom()?,
            };
            match stack.last_mut() {
                Some(top) => top.push(atom),
                None => return Ok(atom),
            }
        }
    }

    fn read_atom(&mut self) -> Result<SExp, ParseError> {
        let c = self.src[self.pos];
        let start = self.pos;
        if c == b'|' {
            self.pos += 1;
            let s = self.pos;
            while self.pos < self.src.len() && self.src[self.pos] != b'|' {
                if self.src[self.pos] == b'\n' {
                    self.line += 1;
                }
                self.pos += 1;
            }
            if self.pos >= self.src.len() {
                return self.err("unterminated quoted symbol");
            }
            let sym = String::from_utf8_lossy(&self.src[s..self.pos]).into_owned();
            self.pos += 1;
            return Ok(SExp::Symbol(sym));
        }
        if c == b'"' {
            self.pos += 1;
            let mut out = Vec::new();
            loop {
                if self.pos >= self.src.len() {
                    return self.err("unterminated string");
                }
                let d = self.src[self.pos];
                self.pos += 1;
                if d == b'"' {
                    if self.pos < self.src.len() && self.src[self.pos] == b'"' {
                        out.push(b'"');
                        self.pos += 1;
                        continue;
                    }
                    break;
                }
                if d == b'\n' {
                    self.line += 1;
                }
                out.push(d);
            }
            return Ok(SExp::Str(String::from_utf8_lossy(&out).into_owned()));
        }
        if c == b'#' {
            self.pos += 1;
            let kind = self.src.get(self.pos).copied();
            self.pos += 1;
            let s = self.pos;
            while self.pos < self.src.len() && self.src[self.pos].is_ascii_alphanumeric() {
                self.pos += 1;
            }
            let digits = String::from_utf8_lossy(&self.src[s..self.pos]).into_owned();
            return match kind {
                Some(b'x')
                    if !digits.is_empty() && digits.chars().all(|c| c.is_ascii_hexdigit()) =>
                {
                    Ok(SExp::Hex(digits))
                }
                Some(b'b')
                    if !digits.is_empty() && digits.chars().all(|c| c == '0' || c == '1') =>
                {
                    Ok(SExp::Binary(digits))
                }
                _ => self.err("bad bit-vector literal"),
            };
        }
        if c == b':' {
            self.pos += 1;
            let s = self.pos;
            while self.pos < self.src.len() && is_symbol_char(self.src[self.pos]) {
                self.pos += 1;
            }
            return Ok(SExp::Keyword(
                String::from_utf8_lossy(&self.src[s..self.pos]).into_owned(),
            ));
        }
        while self.pos < self.src.len() && is_symbol_char(self.src[self.pos]) {
            self.pos += 1;
        }
        if self.pos == start {
            return self.err(&format!("unexpected character '{}'", c as char));
        }
        let tok = String::from_utf8_lossy(&self.src[start..self.pos]).into_owned();
        if tok.bytes().all(|b| b.is_ascii_digit()) {
            return Ok(SExp::Numeral(tok));
        }
        if let Some((a, b)) = tok.split_once('.') {
            if !a.is_empty()
                && !b.is_empty()
                && a.bytes().all(|x| x.is_ascii_digit())
                && b.bytes().all(|x| x.is_ascii_digit())
            {
                return Ok(SExp::Decimal(tok));
            }
        }
        Ok(SExp::Symbol(tok))
    }
}

/// Parses every top-level expression in `src`.
pub fn parse_all(src: &str) -> Result<Vec<SExp>, ParseError> {
    let mut r = Reader::new(src);
    let mut out = Vec::new();
    while let Some(e) = r.next_sexp()? {
        out.push(e);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_atoms_and_lists() {
        let es =
            parse_all("(assert (= x #b101 #xFf 12 1.5 |a b| :named \"s\"\"t\")) ; c\n(x)").unwrap();
        assert_eq!(es.len(), 2);
        let l = es[0].as_list().unwrap();
        assert!(l[0].is_symbol("assert"));
        let inner = l[1].as_list().unwrap();
        assert_eq!(inner[2], SExp::Binary("101".into()));
        assert_eq!(inner[3], SExp::Hex("Ff".into()));
        assert_eq!(inner[4], SExp::Numeral("12".into()));
        assert_eq!(inner[5], SExp::Decimal("1.5".into()));
        assert_eq!(inner[6], SExp::Symbol("a b".into()));
        assert_eq!(inner[7], SExp::Keyword("named".into()));
        assert_eq!(inner[8], SExp::Str("s\"t".into()));
    }

    #[test]
    fn errors() {
        assert!(parse_all("(a").is_err());
        assert!(parse_all(")").is_err());
        assert!(parse_all("#q1").is_err());
    }

    #[test]
    fn deep_nesting() {
        let s = format!("{}x{}", "(".repeat(5000), ")".repeat(5000));
        assert_eq!(parse_all(&s).unwrap().len(), 1);
    }
}

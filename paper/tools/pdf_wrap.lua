-- layout-only filter (no text is changed):
-- 1) very long monospace tokens get invisible breakpoints so they cannot
--    run past the right margin;

local function esc(s)
  s = s:gsub("\\", "\\textbackslash{}")
  s = s:gsub("([_%%#&$])", "\\%1")
  s = s:gsub("%^", "\\^{}")
  s = s:gsub("~", "\\textasciitilde{}")
  return s
end

local function chunk(s)
  -- split on UTF-8 characters, never on bytes: a byte-wise split cuts a
  -- multi-byte CJK character in half and pdftotext shows U+FFFD.
  local out, buf, n = {}, {}, 0
  for _, cp in utf8.codes(s) do
    buf[#buf+1] = utf8.char(cp)
    n = n + 1
    if n == 4 then
      out[#out+1] = esc(table.concat(buf))
      buf, n = {}, 0
    end
  end
  if n > 0 then out[#out+1] = esc(table.concat(buf)) end
  return table.concat(out, "\\allowbreak{}")
end

function Code(el)
  local s = el.text
  -- a long run of hex digits (a digest) sits in a wide column, unbroken
  if #s >= 32 and s:match("^[0-9a-fA-F]+$") then return nil end
  if #s >= 18 and not s:find("[%s{}]") then
    return pandoc.RawInline("latex", "\\texttt{" .. chunk(s) .. "}")
  end
end

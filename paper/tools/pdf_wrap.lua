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
  local out, i, n = {}, 1, #s
  while i <= n do
    out[#out+1] = esc(s:sub(i, i + 7))
    i = i + 8
  end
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

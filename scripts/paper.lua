-- Pandoc layout for the printed paper. Keep the mathematics in Markdown.
local entries = 0

function Pandoc(doc)
  local heading, revision = doc.blocks[1], doc.blocks[2]
  assert(heading.t == "Header" and revision.t == "Para"
         and pandoc.utils.stringify(revision):match("^Revision %d+"),
         "Expected a title and revision line at the top of the paper")
  doc.meta["paper-title"] = heading.content
  doc.meta.revision = revision.content
  doc.blocks:remove(2)  -- The revision appears in every footer.
  assert(entries > 0, "Expected a numbered bibliography at the end of the paper")
  doc.blocks:insert(pandoc.RawBlock("latex", "\\end{thebibliography}"))
  return doc
end

function Header(h)
  if h.level == 2 and pandoc.utils.stringify(h) == "References" then
    return pandoc.RawBlock("latex", "\\clearpage\n\\begin{thebibliography}{99}")
  elseif h.level == 2 and pandoc.utils.stringify(h) == "Proof map" then
    return {pandoc.RawBlock("latex", "\\clearpage"), h}
  elseif h.level == 2 then
    return {pandoc.RawBlock("latex", "\\Needspace{6\\baselineskip}"), h}
  elseif h.level == 3 then
    return {pandoc.RawBlock("latex", "\\Needspace{4\\baselineskip}"), h}
  end
end

function Table(t)
  if #t.colspecs == 3 then
    for i, width in ipairs({0.43, 0.32, 0.25}) do
      t.colspecs[i] = {pandoc.AlignLeft, width}
    end
    for _, cell in ipairs(t.head.rows[1].cells) do
      local label = cell.contents[1]
      label.content = {pandoc.Strong(label.content)}
    end
  end
  return t
end

-- Preserve plain numbered citations in Markdown. Convert Pandoc's escaped
-- brackets in the LaTeX output, including [3,20] and [1, Theorem 11].
local function citation(numbers, locator)
  local option = locator and ("[" .. locator .. "]") or ""
  return "~\\cite" .. option .. "{" .. numbers .. "}"
end

function Para(p)
  local text = pandoc.utils.stringify(p)
  local number = text:match("^%[(%d+)%] ")
  if number then
    entries = entries + 1
    assert(tonumber(number) == entries, "Out-of-order reference " .. number)
    p.content[1] = pandoc.RawInline("latex", "\\bibitem{" .. number .. "}")
    return p
  end
  if text:match("%[%d+") then
    local tex = pandoc.write(pandoc.Pandoc({p}), "latex", {wrap_text = "none"})
    tex = tex:gsub("[ ~]{%[}([%d,]+), ([^{}]+){%]}", citation)
    tex = tex:gsub("[ ~]{%[}([%d,]+){%]}", citation)
    p = pandoc.RawBlock("latex", tex)
  end
  if text:match("^Verification record%.") then
    return {pandoc.RawBlock("latex", "\\Needspace{12\\baselineskip}"), p}
  end
  return p
end

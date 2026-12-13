-- Pandoc layout for the printed paper. Keep the mathematics in Markdown.
function Pandoc(doc)
  local heading, revision = doc.blocks[1], doc.blocks[2]
  assert(heading.t == "Header" and revision.t == "Para"
         and pandoc.utils.stringify(revision):match("^Revision %d+"),
         "Expected a title and revision line at the top of the paper")
  doc.meta["paper-title"] = heading.content
  doc.meta.revision = revision.content
  doc.blocks:remove(2)  -- The revision appears in every footer.
  return doc
end

function Header(h)
  if h.level == 2 and (pandoc.utils.stringify(h) == "References" or pandoc.utils.stringify(h) == "Proof map") then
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

function Para(p)
  local text = pandoc.utils.stringify(p)
  if text:match("^Verification record%.") then
    return {pandoc.RawBlock("latex", "\\Needspace{12\\baselineskip}"), p}
  elseif text:match("^%[%d+%] ") then
    p.content:insert(1, pandoc.RawInline("latex", "\\hangindent=1.6em\\relax{}"))
    return p
  end
end

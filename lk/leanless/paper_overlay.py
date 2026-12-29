"""Optional running headers for the compiled research draft."""
from io import BytesIO
from pathlib import Path
import sys
from pypdf import PdfReader,PdfWriter
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

def decorate(src,dest):
    old=PdfReader(src)
    w=PdfWriter()
    ink,accent,quiet,rule=map(HexColor,('#14283E','#076960','#4B6073','#C3D7D5'))
    for i,page in enumerate(old.pages,1):
        a,b=map(float,[page.mediabox.width,page.mediabox.height])
        buff=BytesIO()
        g=Canvas(buff,pagesize=(a,b))
        x=68
        if i>1:
            section='THE FOLD' if i<=5 else 'THE SAMPLE' if i<=10 else 'ARITHMETIC CODING' if i<=12 else 'DIGITAL PROOFS'
            g.setFillColor(ink)
            g.setFont('Helvetica-Bold',9)
            g.drawString(x,b-40,'TWO SHEARS AND A SHORT SAMPLE')
            g.setFillColor(accent)
            g.setFont('Helvetica-Bold',8)
            g.drawRightString(a-x,b-40,section)
            g.setStrokeColor(rule)
            g.setLineWidth(.55)
            g.line(x,b-51,a-x,b-51)
        else:
            g.setFillColor(accent)
            for k in range(4):
                g.rect(a-x-33+9*k,b-81,6,6,stroke=0,fill=1)
                g.rect(a-x-42+9*k,b-90,6,6,stroke=0,fill=1)
        g.setStrokeColor(rule)
        g.setLineWidth(.55)
        g.line(x,53,a-x,53)
        g.setFillColor(quiet)
        g.setFont('Helvetica',8.4)
        g.drawString(x,37,'Relativized weak pigeonhole principle     /     Research draft')
        g.setFillColor(ink)
        g.setFont('Helvetica-Bold',9.4)
        g.drawRightString(a-x,37,f'{i:02}   /   {len(old.pages):02}')
        g.showPage()
        g.save()
        buff.seek(0)
        page.merge_page(PdfReader(buff).pages[0])
        w.add_page(page)
    w.add_metadata({'/Title':'Two shears and a short sample','/Subject':'The weak pigeonhole principle for a free relation in bounded arithmetic','/Author':'Research draft'})
    with open(dest,'wb') as out:w.write(out)
if __name__=='__main__':decorate(*sys.argv[1:])

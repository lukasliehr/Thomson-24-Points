"""Typeset PROOF.md with vector mathematics. All paths are relative to this file."""
from pathlib import Path
import io, os, re, subprocess
import pypandoc, typst, pymupdf
from reportlab.graphics import renderPDF
from diagram import diagram, write_svg
from reportlab.lib import colors
from reportlab.pdfgen import canvas

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
TMP = ROOT / 'tmp' / 'pdfs'
TMP.mkdir(parents=True, exist_ok=True)
URL = 'https://github.com/lukasliehr/Thomson-24-Points/blob/main/'
source = (ROOT / 'PROOF.md').read_text()
title = source.splitlines()[0][2:]
intro = source.split('\n\n')[2]
source = source[source.index('## 1. Global argument'):]
source = re.sub(r'```math\n(.*?)\n```',lambda m:'\n$$\n'+m[1]+'\n$$\n',source,flags=re.S)
source = source.replace('$`','$').replace('`$','$')
source = re.sub(r'\\tag\{(\d+)\}',r'\\qquad \\text{(\1)}',source)
source = source.replace(r'\mathbin{\mathrm{xor}}',r'\,\mathrm{xor}\,')
source = source.replace('](../',']('+URL)
source = re.sub(r'^## ', '# ',source,flags=re.M)
source = re.sub(r'^### ', '## ',source,flags=re.M)
source = re.sub(r'^#### ', '### ',source,flags=re.M)
(TMP / 'source.md').write_text(source)
args=[pypandoc.get_pandoc_path(),'-f','markdown+tex_math_dollars','-t','typst','--wrap=none']
r=subprocess.run(args,input=source,text=True,capture_output=True,check=True)
if r.stderr:
    print(r.stderr)
(TMP / 'body.typ').write_text(r.stdout)
if '[WARNING]' in r.stderr:
    raise RuntimeError("Inspect the Pandoc math warnings before publishing")
body = r.stdout.replace('times.circle','⊗').replace(' sect ',' ∩ ')
# GitHub includes the numeric part of our headings in the anchors. Pandoc omits it.
body = re.sub(r'#link\(<\d+-', '#link(<', body)
body = body.replace('table.hline(),','')
header = r'''#set document(title: "The Thomson problem for 24 points", date: none)
#set page(paper:"a4",margin:(x:19.5mm,top:21mm,bottom:21mm))
#set text(font:"Libertinus Serif",lang:"en",size:10.7pt,fill:rgb("#162637"))
#set par(justify:true,leading:0.63em,spacing:0.94em)
#set math.equation(numbering:none)
#show math.equation.where(block:true): set block(above:0.84em, below:0.84em)
#show heading.where(level:1): set text(size:16.5pt,fill:rgb("#143550"))
#show heading.where(level:1): set block(above:1.55em, below:0.9em)
#show heading.where(level:2): set text(size:12.5pt,fill:rgb("#006a6a"))
#show heading.where(level:2): set block(above:1.12em, below:0.66em)
#show heading.where(level:3): set text(size:11pt,fill:rgb("#264660"))
#show raw: set text(size:.86em,fill:rgb("#24445e"))
#show link: set text(fill:rgb("#006a72"))
#show table: set text(size:9.55pt)
#set table(inset:(x:4pt,y:4.7pt),stroke:(x:none,y:0.42pt+rgb("#a4bfc8")),
 fill:(x,y)=>if y==0 {rgb("#dcebec")} else if calc.odd(y){rgb("#f3f7f8")}else{white})
#show table.cell.where(y:0): set text(weight:"bold",fill:rgb("#143550"))
#set figure(gap:0.2em)
#show figure: set par(justify:false)
#v(13mm)
#text(size:10pt,fill:rgb("#006a6a"),weight:"bold",tracking:1.4pt)[DISCRETE ENERGY ON THE SPHERE]
#v(3mm)
#text(size:27pt,fill:rgb("#143550"),weight:"bold")[The Thomson problem for 24 points]
#v(2mm)
#text(size:15pt,fill:rgb("#006a6a"))[A computer-assisted proof of global optimality and uniqueness]
#v(7mm)
#text(size:11.5pt)[INTRODUCTION]
#v(90mm)
#line(length:100%,stroke:0.55pt+rgb("#a4bfc8"))
#text(size:11pt,fill:rgb("#143550"),weight:"bold")[Minimum Coulomb energy]
$ 223.347074051805105217600082055860 < E_(min) < 223.347074051805105217600082055861 $
Each unordered pair contributes once. The proof uses no symmetry assumption on a competing configuration.
#v(3mm)
#link("https://github.com/lukasliehr/Thomson-24-Points")[Source, certificates and verification transcripts]
#pagebreak()
#text(size:20pt,weight:"bold",fill:rgb("#143550"))[Contents]
#v(3mm)
#outline(title:none,depth:1,indent:0pt)
#v(6mm)
#text(size:11pt,weight:"bold",fill:rgb("#006a6a"))[How to read the proof]

The opening section gives the complete chain of implications. The remaining sections establish its lemmas, including the arithmetic and coverage conditions for the finite computations. Equation numbering restarts in each section. Paths to programs are relative to the `Certificates` directory in the linked repository.

#v(6mm)
#text(size:11pt,weight:"bold",fill:rgb("#006a6a"))[Where the computation enters]

#table(
 columns:(22%,38%,40%), align:(left,left,left),
 table.header([Sections],[Input],[Outcome]),
 [2–3],[Reference orbit],[Stationary uniqueness radius 1.04],
 [4–10],[An arbitrary minimizer],[Restrictions on hull faces and degrees],
 [11–12],[24,796,229 triangulations],[156 ordered graph records],
 [13–16],[Angular inequalities],[Seven hulls and one set of side bounds],
 [17–23],[Labelled products],[Gram error below 0.733001],
)
#v(4mm)
#text(size:9.6pt)[The norm is Euclidean over unordered pairs. Its square is half the squared Frobenius distance between the two Gram matrices.]
#pagebreak()
'''.replace('INTRODUCTION',intro)
sizes = {
    3: '(31%,13%,13%,43%)', 4:'(37%,11%,17%,35%)',
    8: '(8%,8%,10%,9%,10%,8%,10%,11%,26%)',
    9: '(15%,16%,11%,11%,11%,11%,11%,11%)',
}
def tables(match):
    tables.counter += 1
    return 'columns: '+sizes.get(tables.counter,match[1])+','
tables.counter=0
body = re.sub(r'columns: (.+),$',tables,body,flags=re.M)
body=body.replace('== Summing the bound', '#pagebreak(weak:true)\n== Summing the bound')
tmp=TMP/'paper.typ'
tmp.write_text(header+body)
try:
    raw, warnings=typst.compile_with_warnings(str(tmp))
    for warning in warnings:
        print(warning.diagnostic)
except typst.TypstError as exc:
    print(exc.diagnostic)
    raise
doc=pymupdf.open(stream=raw,filetype='pdf')
print('Rendered',len(doc),'pages. Outline entries',len(doc.get_toc()))
(TMP/'body.pdf').write_bytes(raw)
# The vector drawing and running heads use the same graph as the SVG.
overlay=io.BytesIO()
c=canvas.Canvas(overlay, pagesize=(595.276,841.89),invariant=True)
for j,page in enumerate(doc,1):
    w,h=page.rect.width,page.rect.height
    c.setPageSize((w,h))
    c.setStrokeColor(colors.HexColor('#b2c7cb'))
    c.setLineWidth(.48)
    c.line(55.3,h-43,w-55.3,h-43)
    c.line(55.3,43,w-55.3,43)
    c.setStrokeColor(colors.HexColor('#006f72'))
    c.setLineWidth(1.7)
    c.line(55.3,h-43,87,h-43)
    c.setFillColor(colors.HexColor('#143550'))
    c.setFont('Helvetica-Bold',8.4)
    c.drawString(55.3,h-35,'THOMSON PROBLEM     /     24 POINTS')
    c.setFillColor(colors.HexColor('#006f72'))
    c.setFont('Helvetica',8.4)
    c.drawRightString(w-55.3,h-35,'Computer-assisted proof')
    c.setFillColor(colors.HexColor('#405570'))
    c.setFont('Helvetica',8.2)
    c.drawString(55.3,29,'Global optimality and uniqueness')
    c.drawRightString(w-55.3,29,f'{j:02}   /   {len(doc):02}')
    if j==1:
        graph=diagram()
        c.saveState()
        c.translate(55,312)
        c.scale(.91,.91)
        renderPDF.draw(graph,c,0,0)
        c.restoreState()
    c.showPage()
c.save()
heads=pymupdf.open(stream=overlay.getvalue(),filetype='pdf')
for n,page in enumerate(doc):
    page.show_pdf_page(page.rect,heads,n)
doc.set_metadata({'title':title,'subject':'A computer-assisted proof of global optimality and uniqueness'})
doc.save('Thomson24.pdf',garbage=4,deflate=True,no_new_id=True)
write_svg()

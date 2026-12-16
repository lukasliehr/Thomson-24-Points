"""Orthographic view of the reference graph. Distances are for display only."""
import math
from itertools import permutations, product, combinations
from collections import Counter
from pathlib import Path
from reportlab.graphics.shapes import Drawing, Circle, Line, PolyLine, String
from reportlab.graphics import renderSVG
from reportlab.lib.colors import HexColor

NAVY = '#143550'
TEAL = '#006F72'
COPPER = '#BE5C2F'
SLATE = '#41597B'
INK = '#33485A'
FACE = '#F2F7F9'
HINT = '#AEC4D0'
PAPER = '#FFFFFF'
PALETTE = (TEAL, SLATE, COPPER)


def unit(x):
    norm = math.sqrt(sum(u*u for u in x))
    return [u/norm for u in x]


def points():
    seed = unit((1, .5124883051913102, .2904681240120415))
    for p in permutations(range(3)):
        parity = (-1)**sum(p[i]>p[j] for i,j in combinations(range(3),2))
        for sign in product((-1,1), repeat=3):
            if math.prod(sign) == parity:
                yield [sign[i]*seed[p[i]] for i in range(3)]


def diagram():
    V = list(points())
    assert len(V) == 24
    edges = {}
    for i, j in combinations(range(24),2):
        t = sum(a*b for a,b in zip(V[i],V[j]))
        if t > .60:
            edges[i,j] = 0 if t > .72 else 1 if t > .70 else 2
    assert Counter(edges.values()) == {0:24,1:24,2:12}
    cx, cy, r = 116, 113, 99
    az, el = .263, .379
    def project(p):
        a,b,c = p
        x,y = a*math.cos(az)-b*math.sin(az), a*math.sin(az)+b*math.cos(az)
        return cx+r*x, cy+r*(c*math.cos(el)-y*math.sin(el)), y*math.cos(el)+c*math.sin(el)
    def text(x,y,value,size,color=INK,font='Helvetica'):
        d.add(String(x,y,value,fontName=font,fontSize=size,fillColor=HexColor(color)))
    def line(x1,y1,x2,y2,c,w):
        d.add(Line(x1,y1,x2,y2,strokeColor=HexColor(c),strokeWidth=w))
    d=Drawing(534,226)
    d.add(Circle(cx,cy,r,strokeWidth=.7,strokeColor=HexColor(HINT),fillColor=HexColor(FACE)))
    for front in (False,True):
        for (i,j),k in edges.items():
            vertices=[]
            for h in range(61):
                x,y,z = project(unit([(60-h)*a+h*b for a,b in zip(V[i],V[j])]))
                if (z>=0)==front:
                    vertices.extend((x,y))
            if len(vertices)>=4:
                d.add(PolyLine(vertices,strokeColor=HexColor(PALETTE[k] if front else HINT),
                               strokeWidth=1.65 if front else .75,strokeLineCap=1))
        for p in V:
            x,y,z=project(p)
            if (z>=0)==front:
                d.add(Circle(x,y,3.8 if front else 2.45,strokeColor=HexColor(PAPER),strokeWidth=.85,
                             fillColor=HexColor(NAVY if front else '#88A7B8')))
    text(255,185,'The three edge orbits',16,NAVY,'Helvetica-Bold')
    text(255,166,'24 vertices, 32 triangles and 6 squares',10.7)
    for i,z in enumerate(('Edges','Product','Multiplicity')):
        text([255,370,453][i],136,z,9.3,TEAL,'Helvetica-Bold')
    line(255,129,516,129,HINT,.55)
    for i,(tag,t,n) in enumerate((('Square sides','0.74238','24'),('Other sides','0.70661','24'),('Other sides','0.69828','12'))):
        y=110-i*22
        line(255,y+3,271,y+3,PALETTE[i],2.35)
        text(279,y,tag,10.5)
        text(370,y,t,10.5)
        text(478,y,n,10.5)
    line(255,55,516,55,HINT,.55)
    text(255,36,'Products are truncated. Pale arcs are on the far side.',9,INK,'Helvetica-Oblique')
    return d


def write_svg():
    out = Path(__file__).with_name('configuration.svg')
    renderSVG.drawToFile(diagram(),str(out))
    s = out.read_text()
    s = s.replace('<title>...</title>', '<title>The three edge orbits of the 24-point minimizer</title>')
    s = s.replace('<desc>...</desc>', '<desc>Orthographic view of the 60 edges, colored by the three products.</desc>')
    out.write_text(s)


if __name__ == '__main__':
    write_svg()

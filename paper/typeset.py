"""Recreate the v1.0 preprint with Python 3.12 and ReportLab 4.4.9.
Supply a folder of licensed Windows fonts in SAIL_FONTS if necessary."""
import os,re,html
from pathlib import Path
from reportlab.pdfbase import pdfmetrics as fonts
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph
base=Path(__file__).resolve().parent
folder=Path(os.environ.get('SAIL_FONTS','C:/Windows/Fonts'))
for name,f in [('B','calibrib.ttf'),('S','calibri.ttf'),('T','georgia.ttf'),('R','cambria.ttc'),('M','cambria.ttc'),('C','consola.ttf')]:
    fonts.registerFont(TTFont(name,str(folder/f),subfontIndex=int(name=='M')))
    fonts.registerFontFamily(name,normal=name,bold=name,italic=name,boldItalic=name)
navy='#122D42'
dark='#203344'
teal='#006E70'
gold='#AB501F'
slate='#496475'
line='#D5E1E4'
wash='#EFF6F5'
white='#FFFFFF'
W,H=612,792
L=51; U=W-L; width=U-L
out=base/'SAIL_One_and_Four_v1_0.pdf'
pdf=canvas.Canvas(str(out),pagesize=(W,H),invariant=1,pageCompression=1)
pdf.setTitle('One and four — Nearest midpoint pairs for permutation X-rays')
pdf.setAuthor('Michael S. Moniz')
pdf.setCreator('Solo Artificial Intelligence Laboratory')
pdf.setSubject('S.A.I.L. | Preprint v1.0 | CC BY-NC-SA 4.0')
def col(c):return HexColor(c)
def rect(x,y,w,h,colour):
    if draw:
        pdf.setFillColor(col(colour))
        pdf.rect(x,y,w,h,fill=1,stroke=0)
def label(x,y,text,f='S',size=10,c=navy,align=0):
    if not draw:return
    pdf.setFont(f,size);pdf.setFillColor(col(c))
    (pdf.drawString,pdf.drawCentredString,pdf.drawRightString)[align](x,y,text)
refs=['https://arxiv.org/abs/2608.01442v2','https://doi.org/10.1016/j.endm.2005.05.063','https://doi.org/10.1016/j.laa.2014.02.037','https://arxiv.org/abs/1707.03928','https://arxiv.org/abs/2606.21532']
def math(s):
    s=html.escape(s,quote=False)
    s=re.sub(' {4,}', '\u2003\u2003',s)
    s=re.sub(r'_\{(.*?)\}',r'<sub>\1</sub>',s)
    s=re.sub(r'\^\{(.*?)\}',r'<super>\1</super>',s)
    return '<font name="M">'+s+'</font>'
def rich(s):
    p=s.split('$')
    assert len(p)%2==1,s
    return ''.join(math(x) if i%2 else html.escape(x,quote=False) for i,x in enumerate(p))
def para(s,x,y,w,f,size,lead,c,align=0,kind=1):
    t=(rich(s) if kind==1 else math(s) if kind==2 else s)
    a=Paragraph(t,ParagraphStyle('x',fontName=f,fontSize=size,leading=lead,textColor=col(c),alignment=align,splitLongWords=0,spaceShrinkage=0,spaceBefore=0,spaceAfter=0))
    _,h=a.wrap(w,9999)
    if draw:
        if any((l[0] if isinstance(l,tuple) else l.extraSpace)<-0.5 for l in a.blPara.lines):print('overwidth',pageno,s[:45])
        a.drawOn(pdf,x,y-h)
    return h
def chart(y):
    if draw:
        ps=[[int(k) for k in row.split()[1:]] for row in (base/'example19.log').read_text().splitlines()[1:3]][::-1]
        for t,perm in enumerate(ps):
            x=L+24+260*t
            side=103
            h=side/19
            color=[teal,gold][t]
            for i in range(20):
                rect(x+i*h-.16,y-side,.32,side,line)
                rect(x,y-i*h-.16,side,.32,line)
            for i,j in enumerate(perm):
                rect(x+(j-1)*h+.35,y-(i+1)*h+.35,h-.7,h-.7,color if i+j in {5,6,31,32} else slate)
            label(x+117,y-18,['P   /   PLUS','Q   /   MINUS'][t],'B',10.8,color)
            label(x+117,y-42,['4 choices','1 choice'][t],'T',15,navy)
            label(x+117,y-63,['One of the four','Every nearest'][t],'S',10.5,slate)
            label(x+117,y-76,['partners of Q.','pair uses Q.'][t],'S',10.5,slate)
    return 109
def table(rows,y,size):
    n=len(rows[0])
    proportions={1:[.23,.12,.12,.12,.12,.29],2:[.23,.6,.17],4:[.06,.47,.47],6:[.26,.74],7:[.09,.91],9:[.103,.113]+[.076]*8+[.076,.10],11:[.1,.18,.18,.18,.18,.18],12:[.16]+[.12]*7,13:[.55,.15,.15,.15],14:[.58,.21,.21]}[pageno]
    assert len(proportions)==n
    ts=min(11.1,size) if pageno not in (4,7) else 10.2
    row_h=ts*(1.74 if pageno==9 else 1.95)
    for i,r in enumerate(rows):
        assert len(r)==n
        z=y-i*row_h
        rect(L,z-row_h,width,row_h,navy if not i else wash if i%2 else '#F9FAFB')
        x=L
        for j,cell in enumerate(r):
            w=proportions[j]*width
            c=white if not i else gold if pageno==9 and j==11 else navy if j else teal
            f='B' if not i or j==0 or (pageno==9 and j==11) else 'S'
            h=para(cell,x+5,z-(row_h-ts*1.27)*.5,w-10,f,ts,ts*1.27,c,0 if n<=3 or j==0 else 1)
            if draw:assert h<row_h,(pageno,cell,h)
            x+=w
    return row_h*len(rows)
def compose(page,s,gap):
    y=H-63
    lines=page.splitlines()
    def gapn(n):return n*gap
    skip=False
    for k,row in enumerate(lines):
        if k==0:continue
        if not row:continue
        typ=row[0]
        value=row[2:]
        if typ=='=':
            label(L,y-25,value,'T',30 if pageno==1 else min(23.2,width/fonts.stringWidth(value,'T',1)),navy)
            y-=33+gapn(6)
        elif typ=='+':
            label(L,y-13,value,'T',16,teal)
            y-=18+gapn(6)
        elif typ=='~':
            h=para(value,L,y,width,'S',10.2 if pageno==15 else 9.8,12.6,slate)
            if draw and value.startswith('[') and pageno==15:pdf.linkURL(refs[int(value[1])-1],(L,y-h,U,y),relative=0,thickness=0)
            y-=h+gapn(6)
        elif typ=='#':
            y-=gapn(4)
            label(L,y-12,row[3:],'B',min(14.4,width/fonts.stringWidth(row[3:],'B',1)),teal)
            y-=16+gapn(4)
        elif typ=='|':
            if lines[k-1].startswith('|'):continue
            rows=[]
            for q in lines[k:]:
                if not q.startswith('|'):break
                rows.append(q[1:].split('|'))
            y-=table(rows,y,s)+gapn(8)
        elif typ=='>':
            y-=para(value,L,y,width,'M',s+.9,s*1.6,teal,1,2)+gapn(6)
        elif typ==':':
            label(L+10,y-10,value,'C',10.5,navy)
            y-=13.5+(gapn(6) if not lines[k+1].startswith(':') else 0)
        elif typ=='!':
            head,tail=value.split('     ',1)
            content='<font name="B" color="'+teal+'">'+head+'</font>\u2002'+rich(tail)
            h=para(content,L+12,y-7,width-24,'S',s-.25,(s-.25)*1.25,slate,0,3)
            rect(L,y-14-h,2.5,h+14,teal)
            y-=14+h
        elif typ=='@':
            y-=chart(y)+gapn(1)
        else:
            y-=para(row,L,y,width,'R',s,s*1.31,dark)+gapn(6)
    return y
pages=re.split(r'(?m)(?=^# )',(base/'manuscript.txt').read_text(encoding='utf8').strip())[1:]
for pageno,page in enumerate(pages,1):
    draw=False
    for s0 in range(118,90,-1):
        s=s0/10
        if compose(page,s,.95)>53:break
    for gap0 in range(145,54,-1):
        gap=gap0/100
        if compose(page,s,gap)>54:break
    draw=True
    title=page.splitlines()[0][2:].split('   /   ')[1]
    pdf.bookmarkPage(str(pageno));pdf.addOutlineEntry(title,str(pageno))
    label(L,H-36,'S.A.I.L.     /     MATHEMATICS','B',9.6,teal)
    label(U,H-36,'ONE AND FOUR      /      '+title.upper(),'B',9.6,slate,2)
    rect(L,H-46,width,.6,line)
    y=compose(page,s,gap)
    print(pageno,s,gap,round(y))
    assert y>47
    rect(L,43,width,.6,line)
    label(L,26,'PREPRINT     /     v1.0     /     21 DEC 2026     /     CC BY-NC-SA 4.0','B',9.3,slate)
    label(U,26,f'Michael S. Moniz      /      {pageno:02}   of   {len(pages):02}','S',9.6,slate,2)
    pdf.showPage()
pdf.save()

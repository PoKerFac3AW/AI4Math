from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor as col
import csv,math
from pathlib import Path
def read(file):
 return [{k:float(v) for k,v in r.items()} for r in csv.DictReader(open('data/'+file+'.csv'))]
def chart(name,xx,series,ymax,ticks,band=None):
 w,h=470,150
 c=canvas.Canvas('fig/'+name+'.pdf',pagesize=(w,h))
 def x(a):return 34+425*(a-xx[0])/(xx[-1]-xx[0])
 def y(b):return 20+102*b/ymax
 if band:
  c.setFillColor(col('#fdf1d9'));c.rect(x(band[0]),20,x(band[1])-x(band[0]),102,fill=1,stroke=0)
 for i in range(5):
  yy=y(ymax*i/4);c.setStrokeColor(col('#dbe4e8'));c.setLineWidth(.45);c.line(34,yy,459,yy)
  c.setFillColor(col('#495b71'));c.setFont('Helvetica',8);c.drawRightString(28,yy-3,'%g'%(ymax*i/4))
 for i in ticks:
  c.drawCentredString(x(i),7,str(int(i)))
 for z,(label,data) in enumerate(series):
  a=col(['#006e75','#c04b24','#415a91'][z]);c.setStrokeColor(a);c.setFillColor(a);c.setLineWidth(1.5)
  offset=34+z*150;c.line(offset,138,offset+14,138);c.setFont('Helvetica-Bold',8.7);c.drawString(offset+18,135,label)
  points=[(x(i),y(v)) for i,v in zip(xx,data)]
  for p,q in zip(points,points[1:]): c.line(*p,*q)
  for p in points:c.circle(*p,1.95,fill=1,stroke=0)
 c.save()
r=read('prime_summary')
chart('centers',list(range(10,21)),[('max |S| / X',[a['max_abs_S_over_X'] for a in r]),('max sum |g|',[a['max_gabs'] for a in r]),('RMS(S / X)',[a['rms'] for a in r])],6,range(10,21))
d=[a for a in read('peak_breakdown') if a['j']==20]
chart('layers',list(range(20)),[('sum |B|^2 / (2Xh)',[a['V'] for a in d]),('10 x |g|',[10*abs(a['signed']) for a in d])],28,range(20),(7.5,11.5))
p=read('montgomery');q=read('gap_summary')
assert sum(a['complete_A'] for a in p)==6
chart('pairs',list(range(10,16)),[('A / L^2',[a['partial_A_over_L2'] for a in p if a['complete_A']]),('B mass / L^2',[a['mass']/((a['j']+1)*math.log(2))**2 for a in q if a['complete']]),('B signed / L^2',[a['B_over_L2'] for a in q if a['complete']])],.08,range(10,16))

import csv,numpy as np
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor as col
def plot(name,series,xlabels,top,band=None):
 c=canvas.Canvas('fig/'+name+'.pdf',pagesize=(470,143))
 x=lambda k:32+k*425/(len(xlabels)-1)
 y=lambda v:18+98*v/top
 if band:
  c.setFillColor(col('#fdf1d9'));c.rect(x(band[0]),18,x(band[1])-x(band[0]),98,fill=1,stroke=0)
 for k in range(5):
  yy=y(top*k/4);c.setStrokeColor(col('#d8e3e9'));c.setLineWidth(.5);c.line(32,yy,457,yy)
  c.setFillColor(col('#495b71'));c.setFont('Helvetica',8);c.drawRightString(25,yy-2,'%g'%(top*k/4))
 for k,lab in enumerate(xlabels):c.drawCentredString(x(k),5,str(lab))
 for z,(name,values) in enumerate(series):
  co=col(['#006c75','#c04b24'][z]);c.setStrokeColor(co);c.setFillColor(co);c.setLineWidth(1.6)
  start=34+z*215;c.line(start,131,start+16,131);c.setFont('Helvetica-Bold',9);c.drawString(start+20,128,name)
  pts=[(x(i),y(float(v))) for i,v in enumerate(values)]
  for a,b in zip(pts,pts[1:]):c.line(*a,*b)
  for pt in pts:c.circle(*pt,1.85,fill=1,stroke=0)
 c.save()
a=[r for r in csv.DictReader(open('data/area_by_scale.csv')) if r['j']=='20' and r['sample']=='peak']
plot('area',[('Sum of absolute areas',[r['mass'] for r in a]),('Absolute net area',[abs(float(r['signed'])) for r in a])],range(20),3.2,(7.5,11.5))
a=[r for r in csv.DictReader(open('data/phase_steps.csv')) if r['j']=='20' and r['t']=='15']
plot('phase',[(label,[float(v['energy']) for v in a if v['case']==k]+[float([v for v in a if v['case']==k][-1]['next_energy'])]) for k,label in [('zeta','Actual phases'),('aligned','Aligned control')]],['1/16','1/8','1/4','1/2','1'],2)
a=np.loadtxt('data/full_area.csv',delimiter=',',skiprows=1)
rows=[]
for x in (1024,4096,16384):
 b=a[a[:,0]==x];q=np.percentile(b[:,8],[50,95,100]);rows.append([x,len(b),*q,max(b[:,6]),max(b[:,-1])])
np.savetxt('data/full_summary.csv',rows,delimiter=',',header='X,count,median_ratio,p95_ratio,max_ratio,max_after_local,max_err',comments='')


from pathlib import Path
import zipfile,re,hashlib,sys
p=Path(__file__).resolve().parent
stamp=sys.argv[1]; roots=sys.argv[2:]
if not re.fullmatch(r'[A-Za-z0-9-]+',stamp) or not all(re.fullmatch(r'[A-Za-z0-9]+',x) for x in roots):raise ValueError('invalid module set')
z=p.parent/('PetrowYoung-verified-'+stamp+'.zip')
seen={}
def walk(n):
 if n in seen:return
 for root in (p,p.parent/'weyl-live'):
  f=root/(n+'.lean');o=root/(n+'.olean')
  if f.is_file() and o.is_file():break
 else:raise ValueError(n)
 seen[n]=root
 for a in re.findall(r'(?m)^import (PetrowYoungBlue\w+)',f.read_text(encoding='utf-8-sig')):walk(a)
for n in roots:walk('PetrowYoungBlue'+n)
with zipfile.ZipFile(z,'x',zipfile.ZIP_DEFLATED,compresslevel=4) as ar:
 for n,root in sorted(seen.items()):
  for typ in ['.lean','.olean']:ar.write(root/(n+typ),n+typ)
  f=root/'audit-logs'/('petrow-'+n[len('PetrowYoungBlue'):]+'-current.log')
  if f.is_file() and 'sorryAx' not in f.read_text(encoding='utf-8-sig') and 'error:' not in f.read_text(encoding='utf-8-sig'):ar.write(f,'audit-logs/'+f.name)
print(z.name,len(seen),z.stat().st_size,hashlib.sha256(z.read_bytes()).hexdigest())
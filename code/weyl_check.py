"""Compare the characteristic-function calculation with the Wigner certificate.

This recalculates all continuations from unnormalized Pauli expectations.
Only the prefix representatives and labeling conventions are shared.
Run: python3 weyl_check.py [--write] (requires a C++17 compiler).
"""
from pathlib import Path
import tempfile, csv, io, sys, subprocess, os
from fractions import Fraction as Q
from collections import defaultdict

BASE=Path(__file__).resolve().parent
DATA=BASE.parent/'data'

def data(name):
    with open(DATA/(name+'.csv'),newline='',encoding='ascii') as src:
        return list(csv.DictReader(src))

def audit(write):
    tasks=[(3,0)]
    targets={(3,0):(0,[0])}
    scores4=[[0,0,0],[486,0,0],[0,324,324],[324,243,243]]
    for w in range(1,5):
        tasks.append((4,w,'01'*w+'00'*(4-w)))
        targets[4,w]=(486 if w>1 else 0,scores4[w-1])
    for r in data('pairs'):
        if r['copies']!='5':continue
        num=int(r['index'])
        w=int(r['weight'])
        if (5,num) not in targets:
            tasks.append((5,num,'01'*w+'00'*(5-w),r['second'][1:]))
            targets[5,num]=(int(r['fixed_total']),[])
        targets[5,num][1].append(int(r['adaptive_mass']))
    for r in data('triple_classes'):
        i=int(r['orbit'])
        tasks.append((6,i,r['first'][1:],r['second'][1:],r['third'][1:]))
        targets[6,i]=(int(r['fixed_mass']),[])
    for r in data('continuations'):
        targets[6,int(r['orbit'])][1].append(int(r['adaptive_mass']))
    assert len(tasks)==len(targets)==357
    payload='\n'.join(' '.join(map(str,t)) for t in tasks)+'\n'
    with tempfile.TemporaryDirectory() as where:
        exe=Path(where)/'check'
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',
                        str(BASE/'character.cpp'),'-o',str(exe)],check=True)
        output=subprocess.run([str(exe)],input=payload,text=True,
                              capture_output=True,check=True).stdout.splitlines()
    assert len(output)==len(tasks)
    rows=[]
    fixed=defaultdict(int)
    reflect=defaultdict(int)
    nvals=0
    values={(int(r['copies']),int(r['index']),r['target']):
            (int(r['fixed_mass']),list(map(int,r['adaptive_masses'].split())))
            for r in data('orbit_values')}
    assert len(values)==357*5
    for job,line in zip(tasks,output):
        n,i,flat,cap,penult,last,*a=line.split()
        n,i,flat,cap=map(int,(n,i,flat,cap))
        assert job[:2]==(n,i)
        L=3**(n-3)
        assert len(a)==L+4*(1+L)
        extra=list(map(int,a[L:]))
        a=a[:L]
        assert (flat,list(map(int,a)))==targets[n,i]==values[n,i,'flat']
        for k,t in enumerate(('reflection','either','xi','conjugate')):
            q=extra[k*(L+1):(k+1)*(L+1)]
            assert (q[0],q[1:])==values[n,i,t],(n,i,t,q,values[n,i,t])
            if t=='reflection':assert q[0]==cap
        assert 0<=cap<=flat<=6**n
        nvals+=len(a)
        rows.append([n,i,'|'.join(job[2:]) or 'empty',flat,cap,6**n,'v'+penult,'v'+last])
        fixed[n]=max(fixed[n],flat)
        reflect[n]=max(reflect[n],cap)
    print('Weyl check:',len(tasks),'prefixes and',nvals,'adaptive continuations matched for each of five targets')
    assert nvals==1+12+118*9+234*27
    for n,g,r in [(3,Q(0),Q(0)),(4,Q(3,8),Q(3,8)),(5,Q(3,8),Q(3,8)),(6,Q(41,96),Q(5,12))]:
        assert Q(fixed[n],6**n)==g and Q(reflect[n],6**n)==r
        print(n,'fixed phase',g,'fixed reflection cap',r)
    buf=io.StringIO()
    out=csv.writer(buf,lineterminator='\n')
    out.writerow('copies index prefix fixed_flat_mass fixed_reflection_cap denominator penultimate last'.split())
    out.writerows(rows)
    dest=DATA/'weyl.csv'
    raw=buf.getvalue().encode('ascii')
    if write: dest.write_bytes(raw)
    assert raw==dest.read_bytes()
if __name__=='__main__':
    if not __debug__:raise SystemExit('Do not disable assertions.')
    audit('--write' in sys.argv)


"""Checks of the chain of runs that led to the silica crystal.
python check.py            links between the stages and with the published file (CPU, seconds)
python check.py gap [STAGE ..] [-n K]   gap of the first and the last design of the chain in each stage, calculated again on the CPU with the
                           programs of that stage at the first K (default 4) stored k-points, which are the ones nearest to the band edges
A design is y = (y0, Re a, -Im a), |y[1:]| = 1; the pairs of coefficients are ordered by |G|, so a set with more pairs starts with the pairs of the smaller one.
g in the records is the gap in energy, 2(E2-E1)/(E2+E1); the tables give the gap in frequency."""
import os,sys,json,subprocess
import numpy as np
D=os.path.dirname(os.path.abspath(__file__));J=lambda *a:os.path.join(D,*a)
def rd(f):
    o=[]
    for l in open(f):
        try:o.append(json.loads(l))
        except ValueError:o.append(None)
    return o
fr=lambda g:100*g/(1+(1-g*g/4)**.5)                                                          # gap in frequency, %
# stage, folder, record, line where the next stage starts, class, environment of the plane waves
S=[('1','stage1_scalar_start','R208_0',27,'Crystal',dict(cq=2.,pw=(.62,1.42),gm=1.06)),
   ('2','stage2_normal_rule','R208_0',95,'FF',dict(cq=2.,pw=(.7,1.3),gm=1.06)),
   ('3a','stage3_index_1.45','F208_145a',14,'FF',dict(cq=2.,pw=(.7,1.3),gm=1.06)),
   ('3f','stage3_index_1.45','F208_145f',11,'FF',dict(cq=2.,pw=(.62,1.42),gm=1.06)),
   ('4','stage4_silica_479_pairs','H1444',5,'FF',dict(cq=2.6,pw=(.7,1.3),gm=1.06)),
   ('5','stage5_1731_pairs','K1444a',14,'FF',dict(cq=2.,pw=(.7,1.3),gm=1.6)),
   ('6','stage6_3349_pairs','P1444',10,'FF',dict(cq=2.6,pw=(.7,1.3),gm=2.0))]
start={'2':'R208_0','3a':'light14_R208_0','3f':'F208_145a','4':'h1','5':'H1444','6':'K1444a'}
bad=0
def say(ok,t):
    global bad;bad+=not ok;print(('ok   ' if ok else 'FAIL ')+t)
def compare(a,b):
    """overlap of the coefficients, largest difference after filling a up with zeros, pairs"""
    a,b=np.array(a),np.array(b);P,Q=(len(a)-1)//2,(len(b)-1)//2;c=np.zeros(len(b));c[0]=a[0];n=np.linalg.norm(a[1:]);c[1:1+P]=a[1:1+P]/n;c[1+Q:1+Q+P]=a[1+P:]/n;m=np.linalg.norm(b[1:]);d=np.r_[b[0],b[1:]/m]
    new=np.r_[d[1+P:1+Q],d[1+Q+P:]];return float(c[1:]@d[1:]),float(abs(c-d).max()),P,Q,float(abs(new).max()) if len(new) else 0.
def pick2(L):
    """rule of seq.py for start files: lowest ratio at which the stored gap would close, among the lines with g > -.01"""
    return min((l['R']-l['g']/.06,i) for i,l in enumerate(L,1) if l and l['g']>-.01)[1]
def pick3(L,R0,tol=.08):
    """rule of ex.py at a fixed ratio"""
    return min((-l['g']-.06*(R0-l['R']),i) for i,l in enumerate(L,1) if l and l['g']>-.01 and abs(l['R']-R0)<tol*(R0-1))[1]
def links():
    R={s[0]:rd(J(s[1],'records',s[2]+'.jsonl')) for s in S}
    print('stage  lines  index first -> last used  gap in frequency % first -> last used  fill')
    for s in S:
        L=R[s[0]];a,b=L[0],L[s[3]-1];print(f'{s[0]:5s} {len(L):4d}   {a["index"]:.4f} -> {b["index"]:.4f}           {fr(a["g"]):+.4f} -> {fr(b["g"]):+.4f} (line {s[3]})      {a["fill"]:.4f} -> {b["fill"]:.4f}')
    print()
    for p,s in zip(S,S[1:]):
        l=R[p[0]][p[3]-1];st=[x for x in rd(J(s[1],'start',start[s[0]]+'.jsonl')) if x];o,d,_,_,_=compare(l['y'],st[0]['y']);say(len(st)==1 and d<1e-12,f'{p[0]}:{p[3]} = start file of stage {s[0]} ({start[s[0]]}.jsonl), largest difference {d:.1e}')
        o,d,P,Q,n=compare(l['y'],R[s[0]][0]['y']);say(o>.999999 and d<3e-6 and n<1e-9,f'{p[0]}:{p[3]} -> {s[0]}:1   overlap {o:.8f}, largest difference {d:.1e}, pairs {P} -> {Q}'+(f', largest new coefficient {n:.1e}' if Q>P else ''))
    n=pick2(R['1']);say(n==27,f'stage 2 picks line {n} of the full record of stage 1')
    n=pick3(R['2'],2.1025);say(n==95,f'stage 3 picks line {n} of the full record of stage 2')
    k={f:(lambda l:-l['g']-.06*(2.1025-l['R']))(rd(J('stage3_index_1.45','start',f+'.jsonl'))[0]) for f in ('light14_R208_0','light16b_F208_145','light19_R208_2')};say(min(k,key=k.get)=='light14_R208_0','of the three start files stage 3 takes light14_R208_0 (lowest key: '+', '.join(f'{f} {v:.5f}' for f,v in k.items())+')')
    n=pick3(R['3a'],2.1025);say(n==14,f'second run of stage 3 picks line {n} of the first')
    for t,f in (('4','5'),('5','6')):
        L=R[t];n=max(range(len(L)),key=lambda i:L[i]['g'])+1;say(n==dict((s[0],s[3]) for s in S)[t],f'stage {f} picks line {n} of stage {t} (largest stored gap)')
    f=J('..','crystals','search_format','silica_1.444.jsonl')
    if os.path.exists(f):
        p,l=rd(f)[0],R['6'][9];d=float(abs(np.array(p['y'])-np.array(l['y'])).max());say(d==0 and p['R']==l['R'] and p['g']==l['g'],f'6:10 = crystals/search_format/silica_1.444.jsonl: largest difference {d:.1e}, permittivity {p["R"]}, stored gap {fr(p["g"]):.4f} %')
    else:print('--   crystals/search_format/silica_1.444.jsonl not found (run the program inside the complete repository)')
    last=R['6'][9]['y'];print('\noverlap of the first and the last design of each stage with the published crystal')
    for s in S:print(f'{s[0]:5s} {compare(R[s[0]][0]["y"],last)[0]:.3f} {compare(R[s[0]][s[3]-1]["y"],last)[0]:.3f}')
    print('\nother crystals')
    for n,r,m,st in (('1.52','P152',8,'K152'),('1.40','K1400b',4,'H1414_0_g1.6'),('1.4142','H1414',3,None)):
        d=J('other_crystals','index_'+n);L=rd(os.path.join(d,'records',r+'.jsonl'))
        if st:o,x,P,Q,z=compare(rd(os.path.join(d,'start',st+'.jsonl'))[0]['y'],L[0]['y']);say(o>.999999,f'index {n}: start file -> line 1 overlap {o:.8f}, largest difference {x:.1e}, pairs {P} -> {Q}')
        f=J('..','crystals','search_format','index_'+n+'.jsonl')
        if os.path.exists(f):p=rd(f)[0];x=float(abs(np.array(p['y'])-np.array(L[m-1]['y'])).max());say(x==0,f'index {n}: line {m} = published file, largest difference {x:.1e}, stored gap {fr(L[m-1]["g"]):.4f} %')
def gap(t,n):
    import time,torch
    s=next(s for s in S if s[0]==t);sys.path.insert(0,J(s[1]));sys.dont_write_bytecode=True;torch.set_grad_enabled(False);torch.set_num_threads(int(os.environ.get('OMP_NUM_THREADS','2')))
    if s[4]=='FF':from ff import FF as C
    else:from ho import Crystal as C
    L=rd(J(s[1],'records',s[2]+'.jsonl'));C=C('bcc',208,'P1',dev='cpu',**s[5])
    for i in (1,s[3]):
        l=L[i-1];t0=time.time();w=C.bands(C.eh(np.array(l['y']),l['R']),np.array(l['k'][:n]),l['E']);a,b=w[:,0].max(),w[:,1].min();g=2*(b-a)/(a+b);print(f'stage {t} line {i}: stored {fr(l["g"]):+.4f} %, calculated {fr(g):+.4f} % in frequency ({n} k-points, {C.Nw} waves, {time.time()-t0:.0f} s)',flush=True)
if __name__=='__main__':
    a=sys.argv[1:]
    if not a:links();print('\nall links hold' if not bad else f'\n{bad} checks failed');sys.exit(bad>0)
    n=4
    if '-n' in a:i=a.index('-n');n=int(a[i+1]);del a[i:i+2]
    t=a[1:] or [s[0] for s in S]
    if len(t)==1:gap(t[0],n)
    else:                                                                                     # every stage has its own version of the programs
        for x in t:subprocess.run([sys.executable,os.path.abspath(__file__),'gap',x,'-n',str(n)],check=True)

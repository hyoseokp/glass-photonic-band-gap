"""Bands along a path in the zone and density of states of the crystals of lowest index with doubled cells: python figures/fig_lowest.py 416|832
The cell is drawn when its picture exists (python figures/render_cell.py crystals/doubled_cells/FILE.json figures/cell_416.png 1400, or cell_832.png).
The levels below and above the gap are scaled by about 0.01 % so that the edges agree with those at the highest cut-off of data/edges/doubled_cells_plane_waves.json. The last part of the path passes through the Bloch vectors of the edges, A and B."""
import os
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+'/';D=ROOT+'data/figures/';OUT=ROOT+'figures/'
import json,sys,numpy as np,matplotlib;matplotlib.use('Agg');import matplotlib.pyplot as plt
from PIL import Image
plt.rcParams.update({'font.size':8,'font.family':'Arial','axes.linewidth':.6,'xtick.major.width':.6,'ytick.major.width':.6,'xtick.major.size':2.5,'ytick.major.size':2.5,'xtick.direction':'in','ytick.direction':'in','mathtext.fontset':'custom','mathtext.rm':'Arial','mathtext.it':'Arial:italic','pdf.fonttype':42})
B,O,INK='#1f4fe0','#e3171f','#191919';
N=sys.argv[1];n=int(N)
# edges in energy: at the highest cut-off, at the cut-off of the path, both at the extrema of the zone search
hc,e,lab,wt,cells,step=dict([('416',((.7580509088737388,.7581336032993976),(.7582210116657216,.75831004753552),'Index 1.339','0.006 %',1,.004)),('832',((.7646535,.7647515),(.7647658,.7649516),'Index 1.323','0.006 %',4,.01))])[N]
kn=(3*n*cells/(8*np.pi))**(1/3);lo,up=[v**.5*kn for v in hc];m=(lo+up)/2;print('a/lambda %.4f, gap %.4f %%'%(m,100*(up-lo)/m));e=np.sqrt(e)*kn
d=np.load(D+'bands_doubled_cells.npz');w,l,we=[np.sqrt(d[q+N])*kn for q in('path_levels_','mesh_levels_','edge_path_levels_')];X,g,xe,te=[d[q+N] for q in('path_x_','mesh_weight_','edge_path_x_','edge_path_ticks_')];h=w.shape[1]//2
# the mesh was calculated at a lower cut-off: ratio of the levels at the Bloch vectors that the path and the mesh share
r=np.array([w[i]/l[j] for i,k in enumerate(d['path_k_'+N]) for j,o in enumerate(d['mesh_k_'+N]) if any(abs((np.roll(v,t)-o+.5)%1-.5).max()<1e-9 for v in(k,-k) for t in range(3))])
f=[lo/e[0],up/e[1]];w=w*np.repeat(f,h);l=l*np.repeat([f[0]*r[:,:h].mean(),f[1]*r[:,h:].mean()],h);we=we*np.repeat([lo/we[:,h-1].max(),up/we[:,h].min()],h)
print('scaled by',f,'levels in the gap',((w>lo*1.0000005)&(w<up*.9999995)).sum(),((l>lo*1.000003)&(l<up*.999997)).sum())
Z=.0022;y=(m*(1-Z),m*(1+Z))
fig=plt.figure(figsize=(7.0,2.35));x=.405;p=fig.add_axes([x,.175,.43,.73]);q=fig.add_axes([x+.442,.175,.14,.73])
if os.path.exists(OUT+f'cell_{N}.png'):
    h_,s_,v_=Image.open(OUT+f'cell_{N}.png').convert('RGB').resize((1400,1400),Image.LANCZOS).convert('HSV').split();im=Image.merge('HSV',(h_.point(lambda t:161),s_.point(lambda t:min(255,int(t*1.15))),v_)).convert('RGB');co=json.load(open(OUT+f'cell_{N}.json'));z=1400/Image.open(OUT+f'cell_{N}.png').size[0];co={k:[z*v for v in c] for k,c in co.items()}
    s=fig.add_axes([.0,.0,.305,.93]);s.imshow(np.asarray(im),extent=(0,1400,1400,0),interpolation='none');s.set_xlim(135,1262);s.set_ylim(1330,128);s.axis('off')
    for a,b in [('000','100'),('000','001'),('100','101'),('100','110'),('110','111'),('001','101'),('001','011'),('101','111'),('011','111')]:s.plot(*np.array([co[a],co[b]]).T,color='#555555',lw=.5)
    a,b=np.array(co['000']),np.array(co['100']);o=np.array([a[1]-b[1],b[0]-a[0]]);o=o/np.linalg.norm(o)*42;a,b=a+o,b+o;s.annotate('',xy=a,xytext=b,arrowprops=dict(arrowstyle='<->',lw=.6,color=INK,shrinkA=0,shrinkB=0,mutation_scale=6))
    s.text(*((a+b)/2+o*1.15),'$a_{\\mathrm{c}}$ = %.2f $\\lambda$'%m,ha='center',va='center',rotation=-np.degrees(np.arctan2(b[1]-a[1],b[0]-a[0])),color=INK);fig.text(.004,.945,'(a)',color=INK,va='center');fig.text(x-.078,.945,'(b)',color=INK,va='center')
if N=='416':t=[0,.5,1,1+.5**.5,1+.5**.5+.75**.5,1+2*.5**.5+.75**.5,X[-1]];T=['Γ','X','M','Γ','R','X|R','M'];j=int(np.nonzero(np.diff(X)==0)[0][0])+1
else:t=[0,1,1.5,1.5+.5**.5,1.5+.5**.5+.75**.5,X[-1]];T=['Γ','X','W','L','Γ','K'];j=len(X)
x0=X[-1];ia,ib=[int(np.argmin(abs(xe-v))) for v in te[1:3]]
for v in w.T:
    if v.max()>y[0] and v.min()<y[1]:p.plot(X[:j],v[:j],color=B,lw=.45,zorder=2);p.plot(X[j:],v[j:],color=B,lw=.45,zorder=2)
for v in we.T:
    if v.max()>y[0] and v.min()<y[1]:p.plot(x0+xe,v,color=B,lw=.45,zorder=2)
t=t+[x0+v for v in te[1:]];T=T[:-1]+[T[-1]+'|Γ','A','B','Γ'];p.plot([x0+xe[ia],x0+xe[ib]],[we[ia,h-1],we[ib,h]],'o',ms=2.4,color=O,zorder=4)
for v in t[1:-1]:p.axvline(v,color='#d5d5d5',lw=.5,zorder=1)
for v in(p,q):v.axhspan(lo,up,color=O,alpha=.3,lw=0,zorder=0);v.set_ylim(*y);v.yaxis.set_major_locator(plt.MultipleLocator(step))
p.set_xlim(X[0],x0+xe[-1]);p.set_xticks(t,T);p.tick_params(axis='x',length=0);p.set_ylabel('Frequency  $a_{\\mathrm{c}}/\\lambda$',labelpad=2);p.ticklabel_format(axis='y',useOffset=False)
E_=np.concatenate([np.linspace(y[0],lo,31),np.linspace(up,y[1],31)]);c,_=np.histogram(l.ravel(),E_,weights=np.repeat(g/g.sum(),2*h));c[30]=0;u=(E_[1:]+E_[:-1])/2;dos=c/np.diff(E_)/(3*n/m*(u/m)**2)
q.stairs(dos,E_,orientation='horizontal',fill=True,color=B,lw=0);print('dos max',dos.max());q.set_xlim(0,dos.max()*1.08);q.set_xticks([0,.5],['','0.5']);q.tick_params(labelleft=False);q.set_xlabel('DOS',labelpad=2);q.text(.96,.5,wt,transform=q.transAxes,ha='right',va='center',color=INK);p.text(0,1.035,lab,transform=p.transAxes,ha='left',va='bottom',color=INK)
fig.savefig(OUT+f'fig_lowest_{N}.png',dpi=400);fig.savefig(OUT+f'fig_lowest_{N}.pdf',dpi=600)

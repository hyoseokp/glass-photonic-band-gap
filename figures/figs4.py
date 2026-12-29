"""Figure S4: crystal of index 1.3835. (a) Cubic cell, (b) band structure along the path of Fig. S3 (plane waves, cut-off 10 kn, 104,000 waves) and density of states on a mesh of 27^3 points (cut-off 7 kn, 35,672 waves), both made with bands/path.py. The levels below and above the gap are scaled by less than 0.01 % so that the edges of the gap agree with those of the zone search on grids, extrapolated from 64 and 96 points (gap in bands_index_1.3835.npz)"""
import os
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+'/';D=ROOT+'data/figures/';OUT=ROOT+'figures/'
import json,numpy as np,matplotlib;matplotlib.use('Agg');import matplotlib.pyplot as plt
from PIL import Image
plt.rcParams.update({'font.size':8,'font.family':'Arial','axes.linewidth':.6,'xtick.major.width':.6,'ytick.major.width':.6,'xtick.major.size':2.5,'ytick.major.size':2.5,'xtick.direction':'in','ytick.direction':'in','mathtext.fontset':'custom','mathtext.rm':'Arial','mathtext.it':'Arial:italic','pdf.fonttype':42})
B,O,INK='#1f4fe0','#e3171f','#191919';
fig=plt.figure(figsize=(7.0,2.35));h_,s_,v_=Image.open(D+'cell_index_1.3835.png').convert('RGB').convert('HSV').split();im=Image.merge('HSV',(h_.point(lambda t:161),s_.point(lambda t:min(255,int(t*1.15))),v_)).convert('RGB');co=json.load(open(D+'cell_index_1.3835.json'));x0,x1,y0,y1=135,1262,128,1330
s=fig.add_axes([.0,.0,.305,.93]);s.imshow(np.asarray(im),extent=(0,1400,1400,0),interpolation='none');s.set_xlim(x0,x1);s.set_ylim(y1,y0);s.axis('off')
E=[('000','100'),('000','001'),('100','101'),('100','110'),('110','111'),('001','101'),('001','011'),('101','111'),('011','111')]      # edges in front (the corner 010 is hidden)
for p,q in E:s.plot(*np.array([co[p],co[q]]).T,color='#555555',lw=.5)
p,q=np.array(co['000']),np.array(co['100']);n=np.array([p[1]-q[1],q[0]-p[0]]);n=n/np.linalg.norm(n)*42;p,q=p+n,q+n;s.annotate('',xy=p,xytext=q,arrowprops=dict(arrowstyle='<->',lw=.6,color=INK,shrinkA=0,shrinkB=0,mutation_scale=6));m=(p+q)/2+n*1.15
s.text(*m,'$a$ = 3.16 $\\lambda$',ha='center',va='center',rotation=-np.degrees(np.arctan2(q[1]-p[1],q[0]-p[0])),color=INK)
au=(3*208/(4*np.pi))**(1/3);D_=np.load(D+'bands_index_1.3835.npz');lo,up=D_['gap'];m=(lo+up)/2
def lev(w,e):h=w.shape[1]//2;c=np.array([lo]*h+[up]*h)/np.sqrt(np.repeat(e,h));print('scaled by',c[[0,-1]]/au,'edges here %.6f %.6f, gap %.6f %.6f'%((np.sqrt(w)*c)[:,h-1].max(),(np.sqrt(w)*c)[:,h].min(),lo,up));return np.sqrt(w)*c
w=lev(D_['path'],D_['edges10']);l=lev(D_['mesh'],D_['edges7']);X=D_['x'];g=D_['weight'];Z=.0015;y=(m*(1-Z),m*(1+Z))
for v in(w,l):assert v[:,0].max()<y[0] and v[:,-1].min()>y[1]
x=.405;p=fig.add_axes([x,.175,.43,.73]);q=fig.add_axes([x+.442,.175,.14,.73]);t=[0,1,1.70710678,2.41421356,3.28023897,4.14626437,4.85337115,5.56047793,X[-1]]
for v in w.T:
    if v.max()>y[0] and v.min()<y[1]:p.plot(X,v,color=B,lw=.45,zorder=2)
for v in t[1:-1]:p.axvline(v,color='#d5d5d5',lw=.5,zorder=1)
for z in(p,q):z.axhspan(lo,up,color=O,alpha=.2,lw=0,zorder=0);z.set_ylim(*y);z.yaxis.set_major_locator(plt.MultipleLocator(.002))
p.set_xlim(X[0],X[-1]);p.set_xticks(t,['Γ','H','N','Γ','P','H','N′','Γ','P']);p.tick_params(axis='x',length=0);p.set_ylabel('Frequency  $a/\\lambda$',labelpad=2);p.ticklabel_format(axis='y',useOffset=False)
E_=np.concatenate([np.linspace(y[0],lo,31),np.linspace(up,y[1],31)]);c,_=np.histogram(l.ravel(),E_,weights=np.repeat(g/g.sum(),l.shape[1]));c[30]=0;u=(E_[1:]+E_[:-1])/2;dos=c/np.diff(E_)/(3*208/m*(u/m)**2)
q.stairs(dos,E_,orientation='horizontal',fill=True,color=B,lw=0);print('dos max',dos.max());q.set_xlim(0,.65);q.set_xticks([0,.5],['','0.5']);q.tick_params(labelleft=False);q.set_xlabel('DOS',labelpad=2);q.text(.96,.5,'0.007 %',transform=q.transAxes,ha='right',va='center',color=INK)
p.text(0,1.035,'Index 1.3835',transform=p.transAxes,ha='left',va='bottom',color=INK);fig.text(.004,.945,'(a)',color=INK,va='center');fig.text(x-.078,.945,'(b)',color=INK,va='center')
fig.savefig(OUT+'figs4.png',dpi=400);fig.savefig(OUT+'figs4.pdf',dpi=600)

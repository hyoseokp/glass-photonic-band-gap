"""Figure 1: (a) one cubic cell of the silica crystal of the article, (b) levels and density of states; python figures/fig1.py G1 draws the crystal silica_1.444_G1 in the same way (fig1_G1)"""
import sys;G1=sys.argv[1:]==['G1']
import os
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+'/';D=ROOT+'data/figures/';OUT=ROOT+'figures/'
import json,numpy as np,matplotlib;matplotlib.use('Agg');import matplotlib.pyplot as plt
from PIL import Image
plt.rcParams.update({'font.size':8,'font.family':'Arial','axes.linewidth':.6,'xtick.major.width':.6,'ytick.major.width':.6,'xtick.major.size':2.5,'ytick.major.size':2.5,'xtick.direction':'in','ytick.direction':'in','mathtext.fontset':'custom','mathtext.rm':'Arial','mathtext.it':'Arial:italic','pdf.fonttype':42})
B,O,INK='#1f4fe0','#e3171f','#191919';
fig=plt.figure(figsize=(7.0,2.35));h_,s_,v_=Image.open(D+('cell_silica_G1.png' if G1 else 'cell_silica.png')).convert('RGB').convert('HSV').split();im=Image.merge('HSV',(h_.point(lambda t:161),s_.point(lambda t:min(255,int(t*1.15))),v_)).convert('RGB');co=json.load(open(D+('cell_silica_G1.json' if G1 else 'cell_silica.json')));x0,x1,y0,y1=135,1262,128,1330
s=fig.add_axes([.0,.0,.305,.93]);s.imshow(np.asarray(im),extent=(0,1400,1400,0),interpolation='none');s.set_xlim(x0,x1);s.set_ylim(y1,y0);s.axis('off')
E=[('000','100'),('000','001'),('100','101'),('100','110'),('110','111'),('001','101'),('001','011'),('101','111'),('011','111')]      # edges in front (the corner 010 is hidden)
for p,q in E:s.plot(*np.array([co[p],co[q]]).T,color='#555555',lw=.5)
p,q=np.array(co['000']),np.array(co['100']);n=np.array([p[1]-q[1],q[0]-p[0]]);n=n/np.linalg.norm(n)*42;p,q=p+n,q+n;s.annotate('',xy=p,xytext=q,arrowprops=dict(arrowstyle='<->',lw=.6,color=INK,shrinkA=0,shrinkB=0,mutation_scale=6));m=(p+q)/2+n*1.15
s.text(*m,'$a$ = %s $\\lambda$'%('3.10' if G1 else '3.09'),ha='center',va='center',rotation=-np.degrees(np.arctan2(q[1]-p[1],q[0]-p[0])),color=INK)
fig.text(.004,.945,'(a)',color=INK,va='center');x=.39
for r,(f,n,lab,gt) in enumerate(((D+'bands_silica_1.444%s.npz'%('_G1' if G1 else ''),208,'Silica, index 1.444','0.375' if G1 else '0.31'),)):
    d=np.load(f,allow_pickle=True);a=(3*n/(4*np.pi))**(1/3);fr=lambda e:np.sqrt(e)*a;w,L=fr(d['bands']),fr(d['levels']);h=w.shape[1]//2;lo,up=max(w[:,h-1].max(),L[:,h-1].max()),min(w[:,h].min(),L[:,h].min());m=(lo+up)/2;y=(m*(1-.012),m*(1+.012))
    p=fig.add_axes([x,.165,.44,.74]);q=fig.add_axes([x+.452,.165,.15,.74]);X=d['x'];t=list(d['ticks'])
    for j in range(w.shape[1]):
        if w[:,j].max()>y[0] and w[:,j].min()<y[1]:p.plot(X,w[:,j],color=B,lw=.45,zorder=2)
    for v in t[1:-1]:p.axvline(v,color='#d5d5d5',lw=.5,zorder=1)
    for z in (p,q):z.axhspan(lo,up,color=O,alpha=.2,lw=0,zorder=0);z.set_ylim(*y)
    p.set_xlim(X[0],t[-1]);p.set_xticks(t,[{'G':'Γ','M':'N′'}.get(c,c) for c in str(d['path'])]);p.tick_params(axis='x',length=0)
    e=np.linspace(*y,131);c,_=np.histogram(L.ravel(),e);u=(e[1:]+e[:-1])/2;dos=c/len(L)/(e[1]-e[0]);free=3*n/m*(u/m)**2;q.fill_betweenx(u,0,dos/free,color=B,lw=0,step='mid');q.set_xlim(0,1.9);q.set_xticks([0,1],['','1']);q.tick_params(labelleft=False)
    p.set_ylabel('Frequency  $a/\\lambda$',labelpad=2);p.text(0,1.035,lab,transform=p.transAxes,ha='left',va='bottom',color=INK);q.text(.96,(m-y[0])/(y[1]-y[0]),gt+' %',transform=q.transAxes,ha='right',va='center',color=INK);q.set_xlabel('DOS',labelpad=2)
    fig.text(x-.062,.945,'(%s)'%'bc'[r],color=INK,va='center');print(lab,'plane-wave edges a/lambda %.4f %.4f, gap %.3f %%; levels counted in the drawn gap %d'%(lo,up,100*(up-lo)/m,((L>lo+1e-9)&(L<up-1e-9)).sum()));x+=.34
n='fig1_G1' if G1 else 'fig1';fig.savefig(OUT+n+'.png',dpi=400);fig.savefig(OUT+n+'.pdf',dpi=600)

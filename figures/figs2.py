"""Figure S2: crystal of index 1.52, (a) cell, (b) levels and DOS, (c) largest transmission of slabs"""
import os
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+'/';D=ROOT+'data/figures/';OUT=ROOT+'figures/'
import re
exec(open(ROOT+'figures/fig1.py',encoding='utf-8').read().split('fig=plt.figure',1)[0])    # imports, fonts and colors of Fig. 1
A=[(D+'cell_index_1.52.png',D+'cell_index_1.52.json','2.62',2.6239)]
E=[('000','100'),('000','001'),('100','101'),('100','110'),('110','111'),('001','101'),('001','011'),('101','111'),('011','111')]
fig=plt.figure(figsize=(7.0,2.2));x0,x1,y0,y1=135,1262,128,1330;HT=.87
def cell(left,wid,png,js,lab):
    h_,s_,v_=Image.open(png).convert('RGB').convert('HSV').split();im=Image.merge('HSV',(h_.point(lambda t:161),s_.point(lambda t:min(255,int(t*1.15))),v_)).convert('RGB');co=json.load(open(js))
    ht=wid*7.0/2.2*(y1-y0)/(x1-x0);ax=fig.add_axes([left,.49-ht/2,wid,ht]);ax.imshow(np.asarray(im),extent=(0,1400,1400,0),interpolation='none');ax.set_xlim(x0,x1);ax.set_ylim(y1,y0);ax.axis('off')
    for p,q in E:ax.plot(*np.array([co[p],co[q]]).T,color='#555555',lw=.5)
    p,q=np.array(co['000']),np.array(co['100']);n=np.array([p[1]-q[1],q[0]-p[0]]);n=n/np.linalg.norm(n)*46;p,q=p+n,q+n;ax.annotate('',xy=p,xytext=q,arrowprops=dict(arrowstyle='<->',lw=.6,color=INK,shrinkA=0,shrinkB=0,mutation_scale=5));m=(p+q)/2+n*1.5
    ax.text(*m,'$a$ = '+lab+' $\\lambda$',ha='center',va='center',rotation=-np.degrees(np.arctan2(q[1]-p[1],q[0]-p[0])),color=INK,fontsize=7.5)
W=.27
for r,(f,n,t,gt) in enumerate(((D+'bands_index_1.52.npz',136,'Index 1.52','0.84'),)):
    X0=.505*r;w=W;cell(X0+(W-w)/2,w,*A[r][:3])
    d=np.load(f,allow_pickle=True);a=(3*n/(4*np.pi))**(1/3);fr=lambda e:np.sqrt(e)*a;w,L=fr(d['bands']),fr(d['levels']);h=w.shape[1]//2;lo,up=max(w[:,h-1].max(),L[:,h-1].max()),min(w[:,h].min(),L[:,h].min());m=(lo+up)/2;y=(m*(1-.012),m*(1+.012))
    p=fig.add_axes([.335,.165,.2,.72]);q=fig.add_axes([.543,.165,.075,.72]);X=d['x'];tk=list(d['ticks'])
    for j in range(w.shape[1]):
        if w[:,j].max()>y[0] and w[:,j].min()<y[1]:p.plot(X,w[:,j],color=B,lw=.4,zorder=2)
    for v in tk[1:-1]:p.axvline(v,color='#d5d5d5',lw=.5,zorder=1)
    for z in (p,q):z.axhspan(lo,up,color=O,alpha=.2,lw=0,zorder=0);z.set_ylim(*y)
    p.set_xlim(X[0],tk[-1]);p.set_xticks(tk,[{'G':'Γ','M':'N′'}.get(c,c) for c in str(d['path'])],fontsize=7);p.tick_params(axis='x',length=0)
    e=np.linspace(*y,131);c,_=np.histogram(L.ravel(),e);u=(e[1:]+e[:-1])/2;q.fill_betweenx(u,0,c/len(L)/(e[1]-e[0])/(3*n/m*(u/m)**2),color=B,lw=0,step='mid');q.set_xlim(0,1.9);q.set_xticks([0,1],['','1']);q.tick_params(labelleft=False)
    p.set_ylabel('Frequency  $a/\\lambda$',labelpad=1);p.text(.5,(m-y[0])/(y[1]-y[0]),gt+' %',transform=p.transAxes,ha='center',va='center',color=INK,zorder=5);q.set_xlabel('DOS',labelpad=2)
    fig.text(X0+.006,.95,'('+'ac'[r]+')  '+t,color=INK,va='center');fig.text(.283,.95,'('+'bd'[r]+')',color=INK,va='center')
r=json.load(open(ROOT+'data/slabs/index_1.52.json'))[0];c0=sum(r['gap'])/2;p=fig.add_axes([.715,.165,.275,.72]);p.axvspan(*[g/c0 for g in r['gap']],color=O,alpha=.2,lw=0)
for L,T in zip(r['L'],r['largest']):p.plot(np.array(r['f'])/c0,T,color={10:'#9db4f7',20:B,30:'#0a1f66'}[L],lw=1.3,label=f'{L} cells')
p.set(yscale='log',xlim=(.988,1.011),ylim=(1e-10,1),xlabel='Frequency / mid-gap frequency',ylabel='Largest transmittance');p.set_xticks([.99,1,1.01],['0.99','1.00','1.01']);p.set_yticks([1e-9,1e-6,1e-3,1]);p.yaxis.set_minor_locator(matplotlib.ticker.NullLocator());p.legend(loc='lower left',frameon=False,fontsize=6.5,handlelength=1.,handletextpad=.4,labelspacing=.25,borderpad=.1);fig.text(.655,.95,'(c)',color=INK,va='center')
fig.savefig(OUT+'figs2.png',dpi=400);fig.savefig(OUT+'figs2.pdf',dpi=600)

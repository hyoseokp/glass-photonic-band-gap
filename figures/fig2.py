"""Figure 1(c)-(e), called (a)-(c) here: (a) directions of the Fourier components of the permittivity with |G| <= 2k0(1+D) for 12 and 208 bands, both at index 1.444 (figures/bragg_directions.py), below them two stop bands of the estimated width, displaced by D (to scale), (b) index where the gap closes against the number of bands, (c) width of the gap against the index, points calculated, curves fitted (figures/fit_widths.py)"""
import os
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+'/'
import json,sys,numpy as np,matplotlib;matplotlib.use('Agg');import matplotlib.pyplot as plt
plt.rcParams.update({'font.size':8,'font.family':'Arial','axes.linewidth':.6,'xtick.direction':'in','ytick.direction':'in','xtick.top':True,'ytick.right':True,'xtick.major.width':.6,'ytick.major.width':.6,'xtick.minor.width':.4,'ytick.minor.width':.4,'pdf.fonttype':42,'mathtext.fontset':'custom','mathtext.rm':'Arial','mathtext.it':'Arial:italic'})
B,O,G,INK,MUT='#1f4fe0','#e3171f','#191919','#191919','#8a8a8a';V=json.load(open(ROOT+'data/figures/figure2.json'));K=dict(marker='o',ms=4.5,mec='w',mew=.6,lw=0,zorder=3)
HT=2.3;fig=plt.figure(figsize=(7.,HT));ax=[fig.add_axes((x,y/HT,w,h/HT)) for x,y,w,h in ((.008,.62,.176,1.232),(.210,.62,.176,1.232),(.482,.6,.208,1.484),(.777,.6,.208,1.484))];Z=np.load(ROOT+'data/figures/bragg_directions.npz')
v=np.array([.957,.203,.208]);v/=np.linalg.norm(v);r=np.cross([0,0,1.],v);r/=np.linalg.norm(r);u=np.cross(v,r);w=np.linspace(0,2*np.pi,241)
for a,n,c,s in ((ax[0],'n12',B,'$N$ = 12, $n$ = 1.444'),(ax[1],'n208',O,'$N$ = 208, $n$ = 1.444')):
    p=Z[n];g=p[:,:3]/np.linalg.norm(p[:,:3],axis=1)[:,None];g=np.c_[g@r,g@u,g@v];R=.25*np.sqrt(p[:,3]);a.fill(np.cos(w),np.sin(w),color='#f4f4f4',lw=0,zorder=0);a.plot(np.cos(w),np.sin(w),color=MUT,lw=.7,zorder=4)
    for d,o in sorted(zip(g,R),key=lambda t:t[0][2]):    # circle of each grating on the near side of the sphere, area proportional to the strength |eps_G|/<eps>
        e1=np.cross(d,[0,0,1.] if abs(d[2])<.9 else [1.,0,0]);e1/=np.linalg.norm(e1);e2=np.cross(d,e1);q=np.cos(o)*d+np.sin(o)*(np.cos(w)[:,None]*e1+np.sin(w)[:,None]*e2);f=1 if d[2]>=0 else -1;k=q[:,2]*f<0;q[k,:2]/=np.linalg.norm(q[k,:2],axis=1)[:,None]    # parts behind the rim are put on the rim
        
        if f>0:a.fill(q[:,0],q[:,1],fc=c,lw=0,zorder=3);a.plot(q[:,0],q[:,1],color=c,lw=.35,zorder=3.5)
    for e,l,m,o in zip(np.eye(3),'xyz',(4.15,1.26,1.25),((-.02,-.17),(-.05,.15),(.16,.0))):    # cubic axes from the center: dashed, then solid towards the arrow
        q=np.array([e@r,e@u]);b=(.7 if l=='x' else 1)/np.linalg.norm(q);a.plot(*np.c_[(0,0),b*q],color=INK,lw=.7,ls=(0,(3,2)),zorder=5);a.annotate('',m*q,b*q,arrowprops=dict(arrowstyle='-|>,head_width=.12,head_length=.25',color=INK,lw=.8,shrinkA=0,shrinkB=0),zorder=6,annotation_clip=False);a.text(*(m*q+o),f'$k_{l}$',ha='center',va='center',color=INK,fontsize=7.5,zorder=7,clip_on=False)
    a.plot(0,0,'o',ms=2.2,color=INK,zorder=6)
    a.set(xlim=(-1.06,1.06),ylim=(-1.06,1.06),aspect='equal');a.axis('off');a.text(0,1.42,s,ha='center',va='bottom',color=INK,clip_on=False)
q=fig.add_axes((0,0,.4,.62/HT));q.set(xlim=(0,2.8),ylim=(0,.62));q.axis('off');sc=.0525    # inches per percent of the frequency
for x0,R,t in ((.672,1.172603,'No gap'),(2.086,1.037749,None)):    # two stop bands of width c(D/pi)^(1/2), centers D apart
    D=200*(R-1)/(R+1);W=(1.444-1/1.444)/2*np.sqrt(D/100/np.pi)*100;l,h=x0-sc*D/2,x0+sc*D/2;w=sc*W
    for x,y in ((l,.265),(h,.185)):q.add_patch(plt.Rectangle((x-w/2,y),w,.08,fc='#c9d5fa',ec=B,lw=.7));q.plot([x,x],[y,.4],color=INK,lw=.5,ls=(0,(2,1.5)))
    q.annotate('',(l,.4),(h,.4),arrowprops=dict(arrowstyle='<|-|>,head_width=.08,head_length=.16',color=INK,lw=.6,shrinkA=0,shrinkB=0));q.text(x0,.43,'$D$ = %.1f%%'%D,ha='center',va='bottom',color=INK,fontsize=7.5)
    if W>D:q.add_patch(plt.Rectangle((h-w/2,.185),sc*(W-D),.16,fc=O,ec=O,lw=.3,zorder=5))
    q.text(x0,.08,t or 'Gap $\\simeq$ %.1f%%'%(W-D),ha='center',va='center',color=INK if t else O);print('N estimate: width %.2f shift %.2f'%(W,D))
a=ax[2];L=V['closing_index']
for lat,c,m in (('fcc',B,'o'),('bcc',O,'s'),('sc',G,'D')):r=np.array([(o['bands'],o['index']) for o in L if o['lattice']==lat]);a.plot(*r.T,**{**K,'marker':m,'ms':4.5 if m!='D' else 4.},color=c,label=lat)
a.plot([208,416,832],[1.3835,1.3388,1.323],'-',color=O,lw=.8,zorder=2);a.plot([208,416,832],[1.3835,1.3388,1.323],**{**K,'marker':'*','ms':8},color=O,label='doubled cells');a.axhline(1.32,color=MUT,lw=.8,ls='--',zorder=1);a.text(1.9,1.308,'ice',ha='left',va='top',color=INK,fontsize=7.5);t=[v[1:] for v in V['published_lowest']];a.plot(*np.array(t).T,**{**K,'marker':'^'},color=MUT,label='Itin, arXiv');a.plot(2,1.9,**{**K,'marker':'v'},color=MUT,label='Chen et al.');a.axhline(1.444,color=MUT,lw=.8,ls='--',zorder=1);a.text(1.9,1.434,'silica',ha='left',va='top',color=INK,fontsize=7.5)
a.set(xscale='log',xlim=(1.5,1500),ylim=(1.25,2.05),xlabel='Number of bands below the gap',ylabel='Index where the gap closes');a.set_xticks([2,10,100,1000],['2','10','100','1000']);a.set_yticks([1.4,1.6,1.8,2.]);a.legend(frameon=False,fontsize=7,loc='lower left',bbox_to_anchor=(-.02,.235),handletextpad=.1,labelspacing=.15,borderpad=.2)
a=ax[3];W={136:[(1.45,.168),(1.48,.442),(1.52,.836),(1.6,1.499),(1.7,2.212),(2.,4.797),(2.2,6.6),(2.5,8.8)],208:[(1.3835,.0068),(1.4,.0673),(1.4142,.1475),(1.444,.375)],416:[(1.33884,.0055),(1.34098,.0131),(1.444,.523)],832:[(1.323,0.0064),(1.444,.524)]};W2=sorted(map(tuple,V['two_bands_energy_width']));W[2]=[(i,200*(np.sqrt(1+g/200)-np.sqrt(1-g/200))/(np.sqrt(1+g/200)+np.sqrt(1-g/200))) for i,g in W2 if i<2.6]
sys.path.insert(0,ROOT+'figures');from fit_widths import P as FIT
def est(n,x):
    C=(x-1/x)/2    # largest rms contrast of a material of index x in air
    if n==2:return 100*(.3680*C-(8-2*15**.5))    # diamond: (1+sqrt2)/2 times one of the four gratings, minus the overlap
    R={136:1.051570,208:1.037749,416:None,832:None}[n];D={416:.03465,832:.02963}[n] if R is None else 2*(R-1)/(R+1);return 100*(C*np.sqrt(D/np.pi)-D)
for n,c,m in ((136,INK,'s'),(208,O,'s')):    # 416 and 832 bands: Fig. 3(a); 208 bands red as in (a)
    r=np.array(W[n]);A,n0,p=FIT[n];x=n0+np.geomspace(1e-4,.6,2000);y=A*(x-n0)**p;k=(y>.002)&(x<(1.75 if n==136 else 1.56));a.plot(x[k],y[k],'-',color=c,lw=1.1,zorder=2);a.plot(*r.T,**{**K,'marker':m},color=c);print(n,'estimated',np.round(est(n,r[:,0]),2),'calculated',np.round(r[:,1],3))
a.plot(*np.array(V['published']).T,**{**K,'marker':'^'},color=MUT)
for (n,c,m),t in zip(((136,INK,'s'),(208,O,'s')),('136 bands','208 bands')):a.plot([],[],**{**K,'marker':m},color=c,label=t)
a.plot([],[],**{**K,'marker':'^'},color=MUT,label='Itin, arXiv');a.legend(frameon=False,fontsize=7,loc='lower right',handletextpad=.1,labelspacing=.15,borderpad=.2)
a.set(yscale='log',xlim=(1.35,1.8),ylim=(.002,5),xlabel='Refractive index',ylabel='Gap width (% of frequency)');a.set_yticks([.01,.1,1],['0.01','0.1','1']);a.set_xticks([1.4,1.5,1.6,1.7,1.8])
for x,s in ((.004,'c'),(.418,'d'),(.714,'e')):fig.text(x,.955,f'({s})',ha='left',va='center',color=INK)
fig.savefig(ROOT+'figures/fig2.png',dpi=400);fig.savefig(ROOT+'figures/fig2.pdf',dpi=400);b=ax[2].get_position();print('panel ratio %.2f'%(b.width*7/(b.height*HT)),'2 bands',np.round(W[2],3).tolist())

"""Figure 2: (a) directions of the Fourier components of the permittivity near |G| = 2k0 for 12 and 208 bands, (b) index where the gap closes against the number of bands, (c) width of the gap against the index. Widths are relative widths in frequency from the band edges (python tables.py gaps)"""
import os
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+'/';D=ROOT+'data/figures/';OUT=ROOT+'figures/';
import json,numpy as np,matplotlib;matplotlib.use('Agg');import matplotlib.pyplot as plt
plt.rcParams.update({'font.size':8,'font.family':'Arial','axes.linewidth':.6,'xtick.direction':'in','ytick.direction':'in','xtick.top':True,'ytick.right':True,'xtick.major.width':.6,'ytick.major.width':.6,'xtick.minor.width':.4,'ytick.minor.width':.4,'pdf.fonttype':42,'mathtext.fontset':'custom','mathtext.rm':'Arial','mathtext.it':'Arial:italic'})
B,O,G,INK,MUT='#1f4fe0','#e3171f','#191919','#191919','#8a8a8a';V=json.load(open(D+'figure2.json'));K=dict(marker='o',ms=4.5,mec='w',mew=.6,lw=0,zorder=3)
fig=plt.figure(figsize=(7.,2.12));ax=[fig.add_axes(b) for b in ((.012,.165,.196,.647),(.212,.165,.196,.647),(.482,.2,.208,.7),(.777,.2,.208,.7))];Z=np.load(D+'bragg_directions.npz')
v=np.array([.62,-.44,.40]);v/=np.linalg.norm(v);r=np.cross([0,0,1.],v);r/=np.linalg.norm(r);u=np.cross(v,r);w=np.linspace(0,2*np.pi,241)
for a,n,c,s in ((ax[0],'fcc12',B,'12 bands'),(ax[1],'f1444',O,'208 bands')):
    p=Z[n];g=p[:,:3]/np.linalg.norm(p[:,:3],axis=1)[:,None];x,y,z=g@r,g@u,g@v;a.fill(np.cos(w),np.sin(w),color='#f4f4f4',lw=0,zorder=0);a.plot(np.cos(w),np.sin(w),color=MUT,lw=.7,zorder=1)
    for i,f,k in ((z<0,.18,2),(z>=0,.9,3)):a.scatter(x[i],y[i],s=620*p[i,3],color=c,alpha=f,lw=0,zorder=k)
    a.set(xlim=(-1.06,1.06),ylim=(-1.06,1.06),aspect='equal');a.axis('off');a.text(0,1.13,s,ha='center',va='bottom',color=INK,clip_on=False)
a=ax[2];L=V['closing_index']
for lat,c,m in (('fcc',B,'o'),('bcc',O,'s'),('sc',G,'D')):r=np.array([(o['bands'],o['index']) for o in L if o['lattice']==lat]);a.plot(*r.T,**{**K,'marker':m,'ms':4.5 if m!='D' else 4.},color=c,label=lat)
t=[[2,1.9]]+[v[1:] for v in V['published_lowest']];a.plot(*np.array(t).T,**{**K,'marker':'^'},color=MUT,label='published');a.axhline(1.444,color=MUT,lw=.8,ls='--',zorder=1);a.text(1.9,1.434,'silica',ha='left',va='top',color=INK,fontsize=7.5)
a.set(xscale='log',xlim=(1.5,500),ylim=(1.35,2.05),xlabel='Number of bands below the gap',ylabel='Index where the gap closes');a.set_xticks([2,10,100],['2','10','100']);a.set_yticks([1.4,1.6,1.8,2.]);a.legend(frameon=False,fontsize=7,loc='lower left',bbox_to_anchor=(-.02,.17),handletextpad=.1,labelspacing=.25,borderpad=.2)
a=ax[3];W={136:[(1.52,.8355),(1.6,1.499),(1.7,2.212),(2.,4.797),(2.2,6.6),(2.5,8.8)],208:[(1.4,.0485),(1.4142,.0905),(1.444,.310)]};W2=sorted(map(tuple,V['two_bands_energy_width']));W[2]=[(i,200*(np.sqrt(1+g/200)-np.sqrt(1-g/200))/(np.sqrt(1+g/200)+np.sqrt(1-g/200))) for i,g in W2 if i<2.6]
for n,c,m in ((2,B,'o'),(136,O,'s'),(208,O,'s')):r=np.array(W[n]);a.plot(*r.T,'-',color=c,lw=1.1,zorder=2);a.plot(*r.T,**{**K,'marker':m},color=c)
a.plot(*np.array(V['published']).T,**{**K,'marker':'^'},color=MUT)
for x,y,s,h in ((2.03,15.,'2 bands','right'),(2.13,2.75,'136 bands','left'),(1.475,.105,'208 bands','left'),(1.66,.6,'published','left')):a.text(x,y,s,ha=h,va='center',color=INK,fontsize=7.5)
a.set(yscale='log',xlim=(1.34,2.6),ylim=(.03,30),xlabel='Refractive index',ylabel='Gap width (% of frequency)');a.set_yticks([.1,1,10],['0.1','1','10']);a.set_xticks([1.4,1.8,2.2,2.6])
for x,s in ((.004,'a'),(.418,'b'),(.714,'c')):fig.text(x,.955,f'({s})',ha='left',va='center',color=INK)
fig.savefig(OUT+'fig2.png',dpi=400);fig.savefig(OUT+'fig2.pdf');b=ax[2].get_position();print('panel ratio %.2f'%(b.width*7/(b.height*2.12)),'2 bands',np.round(W[2],3).tolist())

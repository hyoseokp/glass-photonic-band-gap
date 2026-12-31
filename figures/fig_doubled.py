"""Fig. 3 of the letter: gap width against the index for N = 208, 416, 832 and lowest index with a verified gap against N"""
import numpy as np,matplotlib;matplotlib.use('Agg');import matplotlib.pyplot as plt
plt.rcParams.update({'font.family':'serif','font.serif':['Arial'],'mathtext.fontset':'stix','font.size':8,'axes.linewidth':.6,'xtick.direction':'in','ytick.direction':'in','xtick.top':True,'ytick.right':True,'pdf.fonttype':42})
import json,os,sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)));from fit_widths import P as FIT
R,B,K='#d7191c','#1f4fd8','k'
W={208:([1.3835,1.40,1.4142,1.444],[.0068,.0673,.1475,.375]),416:([1.33884,1.34098,1.444],[.0055,.0131,.523]),832:([1.323,1.444],[0.0064,.524])}      # widths with the most plane waves
low={n:W[n][0][0] for n in W}
f,(a,b)=plt.subplots(1,2,figsize=(3.4,1.75),gridspec_kw=dict(width_ratios=[1.25,1],wspace=.58,left=.125,right=.985,bottom=.2,top=.95))
for n,c,m in ((208,K,'s'),(416,B,'o'),(832,R,'D')):A,n0,p=FIT[n];x=n0+np.geomspace(1e-4,.2,900);a.plot(x,A*(x-n0)**p,'-',c=c,lw=1);a.plot(*W[n],c=c,marker=m,ms=3.5,lw=0,mec='w',mew=.4,zorder=3)
a.axvline(1.444,c='.5',lw=.6,ls='--');a.axvline(1.32,c='.5',lw=.6,ls='--');a.text(1.4405,.0026,'silica',ha='right',color='.35');a.text(1.318,.95,'ice',ha='right',color='.35')
a.text(1.392,.016,'208',color=K);a.text(1.3455,.0125,'416',color=B);a.text(1.327,.3,'$N=832$',color=R)
a.set(xlim=(1.30,1.45),ylim=(.002,1.5),yscale='log',yticks=[.01,.1,1],yticklabels=['0.01','0.1','1'],xlabel='Refractive index',ylabel='Gap width (% of frequency)',xticks=[1.30,1.35,1.40,1.45]);a.text(-.24,1.0,'(a)',transform=a.transAxes)
c=np.sqrt(np.pi*np.array([.03705,.03465,.02963]));e=c+np.sqrt(c*c+1);x=[208,416,832]
b.plot(x,e,'--',c='.45',lw=.9);b.text(330,1.401,'Eq. (2)',color='.35');b.plot(208,low[208],'s',c=K,ms=4);b.plot(416,low[416],'o',c=B,ms=4);b.plot(832,low[832],'D',c=R,ms=4)
b.axhline(1.32,c='.5',lw=.6,ls='--');b.text(180,1.3212,'ice',color='.35');b.set_xscale('log');b.minorticks_off();b.set(xlim=(165,1050),ylim=(1.30,1.42),yticks=[1.30,1.34,1.38,1.42],xticks=x,xticklabels=x,xlabel='Bands below the gap, $N$',ylabel='Lowest index with a gap');b.text(-.42,1.0,'(b)',transform=b.transAxes);b.yaxis.labelpad=2
f.savefig('figures/fig_doubled.pdf',bbox_inches='tight');f.savefig('figures/fig_doubled.png',dpi=400,bbox_inches='tight')

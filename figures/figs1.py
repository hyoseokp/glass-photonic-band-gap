"""Figure S1: Fourier components of the permittivity against |G|/2k0 for 12 and 208 bands"""
import os
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+'/';D=ROOT+'data/figures/';OUT=ROOT+'figures/';
import numpy as np,matplotlib;matplotlib.use('Agg');import matplotlib.pyplot as plt
plt.rcParams.update({'font.size':8,'font.family':'Arial','axes.linewidth':.6,'xtick.direction':'in','ytick.direction':'in','xtick.top':True,'ytick.right':True,'xtick.major.width':.6,'ytick.major.width':.6,'xtick.minor.width':.4,'ytick.minor.width':.4,'pdf.fonttype':42,'mathtext.fontset':'custom','mathtext.rm':'Arial','mathtext.it':'Arial:italic'})
B,O,MUT='#1f4fe0','#e3171f','#8a8a8a'
fig,a=plt.subplots(figsize=(3.4,2.3));Z=np.load(D+'fourier_components.npz')
for n,c,ms,z in (('fcc12',B,3.6,3),('f1444',O,2.4,4)):
    p=Z[n];p=p[p[:,1]>.002];a.vlines(p[:,0],0,p[:,1],color=c,lw=.35 if n=='f1444' else .7,alpha=.45,zorder=z-1);a.plot(*p.T,'o',color=c,ms=ms,mec='w',mew=.35,zorder=z);a.plot([],[],'o',color=c,ms=4.5,mec='w',mew=.6,label={'fcc12':'12 bands','f1444':'208 bands'}[n])
a.axvline(1,color=MUT,lw=.8,ls='--',zorder=1);a.legend(frameon=False,fontsize=7.5,loc='upper right',handletextpad=.1,labelspacing=.3,borderpad=.2)
a.set(xlim=(.3,1.6),ylim=(0,.125),xlabel='$|G|\\,/\\,2k_0$',ylabel='Fourier component $|\\epsilon_G|\\,/\\,\\langle\\epsilon\\rangle$');a.set_xticks([.5,1,1.5],['0.5','1','1.5']);a.set_yticks([0,.05,.1],['0','0.05','0.1'])
fig.tight_layout(pad=.4);fig.savefig(OUT+'figs1.png',dpi=400);fig.savefig(OUT+'figs1.pdf')

"""Figure 4 (End Matter): relative width in frequency against the rms contrast: bound for light and scalar waves, exact scalar crystals, light crystals"""
import os
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))+'/';D=ROOT+'data/figures/';OUT=ROOT+'figures/';
import json,numpy as np,matplotlib;matplotlib.use('Agg');import matplotlib.pyplot as plt
plt.rcParams.update({'font.size':8,'font.family':'Arial','axes.linewidth':.6,'xtick.direction':'in','ytick.direction':'in','xtick.top':True,'ytick.right':True,'xtick.major.width':.6,'ytick.major.width':.6,'xtick.minor.width':.4,'ytick.minor.width':.4,'pdf.fonttype':42,'mathtext.fontset':'custom','mathtext.rm':'Arial','mathtext.it':'Arial:italic'})
B,O,INK,MUT='#1f4fe0','#e3171f','#191919','#8a8a8a';b=np.loadtxt(D+'bound_curve.txt');s=np.loadtxt(D+'exact_structures.txt');h=json.load(open(D+'contrast.json'))
fig,a=plt.subplots(figsize=(3.4,2.45));c=np.geomspace(.015,1.2,50);a.plot(c,c,'--',color=MUT,lw=.9);a.plot(b[:,0],b[:,2],color=B,lw=1.3);a.plot(b[:,0],b[:,3],color=O,lw=1.3)
c=np.geomspace(.015,.9,50);a.plot(c,.3145/2*c**2,color=B,lw=.8,ls=':');p=np.array([max((r for r in s if r[0]==m),key=lambda r:r[3]/r[2]**2) for m in np.unique(s[:,0]) if m>1]);a.plot(p[:,2],p[:,4],'o',color=B,ms=4,mec='w',mew=.6,zorder=4)
L=np.array([(.3394,.000485),(h['1.4142']['c'],.000905),(.3711,.00310),(.4241,.008355),(h['1.60']['c'],.01499),(h['1.70']['c'],.02212),(h['2.00']['c'],.04797)]);a.plot(*L.T,'s-',color=O,ms=4.2,mec='w',mew=.6,lw=1.,zorder=4)
F=np.array([(.3394,.231),(.3711,.256),(.4241,.305)]);a.plot(*F.T,'s',color='w',mec=O,mew=.9,ms=3.8,zorder=4)
for x,y,t,r,k in ((.026,.047,'linear bound',36,INK),(.05,.0068,'bound of this work',0,INK),(.105,.00075,'exact scalar\nstructures',0,INK),(.5,.0011,'crystals of\nthis work',0,INK)):a.text(x,y,t,ha='left',va='center',rotation=0 if t!='linear bound' else 15.4,rotation_mode='anchor',color=k,fontsize=7.5,linespacing=1.05)
a.set(xscale='log',yscale='log',xlim=(.018,1.1),ylim=(4e-5,1.1),xlabel='rms contrast $c$',ylabel='Relative width in frequency');a.set_xticks([.02,.1,1],['0.02','0.1','1']);fig.tight_layout(pad=.4);fig.savefig(OUT+'fig4.png',dpi=400);fig.savefig(OUT+'fig4.pdf');q=a.get_position();print('panel ratio %.2f'%(q.width*3.4/(q.height*2.45)));print('scalar points',p[:,[0,2,4]].round(4).tolist())

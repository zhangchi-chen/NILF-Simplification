"""Render the private GitHub chart without external resources."""
from functools import lru_cache
from pathlib import Path
import os
from PIL import Image, ImageDraw, ImageFont

NAVY, BLUE, GOLD = "#102D48", "#007878", "#BF5E1B"
TEXT, MUTED, PALE = "#102D48", "#506981", "#DBE5EC"

def plot(rows):
    scale = 2
    im = Image.new("RGB", (1200*scale, 564*scale), "#F8FBFD")
    draw = ImageDraw.Draw(im)
    @lru_cache(None)
    def font(size, bold):
        fonts = Path(os.environ.get("WINDIR", "C:/Windows")) / "Fonts"
        file = os.getenv("NILF_FONT_BOLD" if bold else "NILF_FONT") or fonts / ("msyhbd.ttc" if bold else "msyh.ttc")
        return ImageFont.truetype(str(file), size*scale)
    def label(x, y, s, size=18, color=TEXT, bold=False, anchor="lm"):
        draw.text((x*scale, y*scale), s, font=font(size,bold), fill=color,anchor=anchor)
    def line(coords, color, width=1):
        draw.line([(x*scale,y*scale) for x,y in coords],fill=color,width=width*scale,joint="curve")
    def dot(x,y,r,color,inside):
        draw.ellipse(((x-r)*scale,(y-r)*scale,(x+r)*scale,(y+r)*scale), fill=inside,outline=color,width=3*scale)
    series = [[rows[0][key]-r[key] for r in rows] for key in ('lines','lines_i','lines_ii')]
    label(38,41,"累计减少的 Lean 有效行数",27,NAVY,True)
    label(38,82,"相对入库基线  ·  排除注释、空行及公共依赖",17,MUTED)
    for j,(color,title) in enumerate([(NAVY,'合计'),(BLUE,'Part I'),(GOLD,'Part II')]):
        x=493+231*j
        line([(x,35),(x+30,35)],color,4)
        dot(x+15,35,6,color,"white")
        label(x+43,34,title,18,color,True)
        label(x,79,f"{series[j][-1]:,}",33,color,True)
    line([(38,116),(1162,116)],PALE)
    left,right,top,bottom=95,980,163,490
    n=len(rows)
    peak=max(max(x) for x in series)
    step=next(s for k in range(12) for s in (10**k,2*10**k,5*10**k) if s*5>=peak)
    low=min(0,min(min(x) for x in series)//step)
    high=max(1,(peak+step-1)//step)
    def x(j):return round(left+(right-left)*j/max(1,n-1))
    def y(v):return round(bottom-(bottom-top)*(v/step-low)/(high-low))
    for tick in range(low,high+1):
        yy=y(tick*step)
        line([(left,yy),(right,yy)], PALE if tick else "#9AB0C2")
        label(left-17,yy,f"{tick*step:,}",17,MUTED,anchor='rm')
    ticks = max(1,(n-1+7)//8)
    for j in range(n):
        if j==n-1 or (j%ticks==0 and j<n-ticks):
            label(x(j),526,("基线" if j==0 else f"第 {j+1} 轮"),17,MUTED,anchor="mm")
    tips=[]
    for j,(name,c) in enumerate([("合计",NAVY),("Part I",BLUE),("Part II",GOLD)]):
        pts=[(x(k),y(v)) for k,v in enumerate(series[j])]
        if n>1:line(pts,c,5 if j==0 else 3)
        for xx,yy in pts[1:]:
            if n<20 or xx==right:dot(xx,yy,7,c,'white')
        tips.append((pts[-1][1],name,c,series[j][-1]))
    dot(left,y(0),6,NAVY,"white")
    last=top-48
    for k,(yy,name,c,value) in enumerate(sorted(tips)):
        new=max(last+36,min(yy,bottom-36*(2-k)))
        line([(right+10,yy),(right+30,new),(right+38,new)],c,2)
        label(right+46,new,f"{name}  {value:,}",17,c,True)
        last=new
    if n<=8:
        for j in range(1,n-1):
            label(x(j),y(series[0][j])-26,f"{series[0][j]:,}",19,NAVY,True,"mm")
    return im.resize((1800,846), Image.Resampling.LANCZOS)

#!/usr/bin/env python3
"""Exhaustive check of the IRPEF model in LeanLeggi/Sistema/Irpef.lean: evaluate
disposable income at every cent from 0 to 100,000 euro and list every point
where one more cent of income leaves less money. Same formulas as the Lean
model (2027 rules, whole year, single, one kind of income)."""
# cents; full-year, single, only that income type
def lorda(R):
    if R<=2800000: return R*23//100
    if R<=5000000: return 644000+(R-2800000)*33//100
    return 644000+726000+(R-5000000)*43//100
def r4(n,d): return n*10000//d   # ratio truncated to 4 decimals (x10000)
def detr_dip(R):
    if R<=1500000: return 195500
    if R<=2800000: return 191000+119000*r4(2800000-R,1300000)//10000
    if R<=5000000: return 191000*r4(5000000-R,2200000)//10000
    return 0
def magg_dip(R): return 6500 if 2500000<R<=3500000 else 0
def ulteriore(R):
    if 2000000<R<=3200000: return 100000
    if 3200000<R<=4000000: return 100000*(4000000-R)//800000
    return 0
def TI(R):
    l=lorda(R); d=detr_dip(R)
    if not l>d-7500: return 0
    if R<=1500000: return 120000
    if R<=2800000: return min(120000,max(0,d-l))
    return 0
def somma(R):
    if R>2000000: return 0
    p=71 if R<=850000 else 53 if R<=1500000 else 48
    return R*p//1000
def D_dip(R):
    tax=max(0,lorda(R)-detr_dip(R)-magg_dip(R)-ulteriore(R))
    return R-tax+TI(R)+somma(R)
def detr_pens(R):
    if R<=850000: return 195500
    if R<=2800000: return 70000+125500*r4(2800000-R,1950000)//10000
    if R<=5000000: return 70000*r4(5000000-R,2200000)//10000
    return 0
def D_pens(R): return R-max(0,lorda(R)-detr_pens(R)-(5000 if 2500000<R<=2900000 else 0))
def detr_aut(R):
    if R<=550000: return 126500
    if R<=2800000: return 50000+76500*r4(2800000-R,2250000)//10000
    if R<=5000000: return 50000*r4(5000000-R,2200000)//10000
    return 0
def D_aut(R): return R-max(0,lorda(R)-detr_aut(R)-(5000 if 1100000<R<=1700000 else 0))
if __name__=='__main__':
    for name,D in [('dip',D_dip),('pens',D_pens),('aut',D_aut)]:
        prev=D(0); drops=[]
        for R in range(1,10000001):
            v=D(R)
            if v<prev-1: drops.append((R-1,prev,v,prev-v))  # ignore 1-cent rounding
            prev=v
        print(name,len(drops)); [print('  at',a/100,'D',p/100,'->',v/100,'loss',d/100) for a,p,v,d in drops[:40]]

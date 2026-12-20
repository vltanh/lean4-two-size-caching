"""Reproducible finite checks. The general proof makes no use of the program."""
import csv
import sys
from itertools import combinations
from reduction import reduce_graph, coloring, replay, witness
from solver import decide, endpoints


def cases():
    complete = lambda n: list(combinations(range(n),2))
    for n in [1, 2]:
        yield 'K'+str(n), n, complete(n), (1,2,1,1), False
    for sizes in [(1,2,1,1), (1,2,1,2), (2,3,2,3), (1,7,3,1), (100,101,1,1)]:
        for name,n,edges in [('K3',3,complete(3)), ('K4-e',4,complete(4)[:-1]),
                             ('K4',4,complete(4))]:
            yield name,n,edges,sizes,True
    yield 'W6',6,[(i,(i+1)%5) for i in range(5)] + [(5,i) for i in range(5)], (1,2,1,1),True
    yield 'W6-e',6,[(i,(i+1)%5) for i in range(5)] + [(5,i) for i in range(4)], (1,2,1,1),True


def main():
    writer = csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow(['graph','a','b','p','q','capacity','requests','budget',
                     'colorable','clique_presolve','bypass_MILP','forced_MILP',
                     'forced_witness_peak'])
    for name,n,edges,params,bounds in cases():
        col = coloring(n,edges)
        graph_yes = col is not None
        instance = reduce_graph(n,edges,*params)
        endpoints(instance.requests,len(instance.sizes))
        peak = ''
        if graph_yes:
            keep = witness(instance,col)
            for forced in [False,True]:
                value,peak = replay(instance,keep,forced)
                assert value == instance.budget
        results = [decide(instance,forced,bounds) for forced in (False,True)]
        assert results == [graph_yes]*2
        writer.writerow([name,*params,instance.capacity,len(instance.requests),
                         instance.budget,graph_yes,bounds,*results,peak])
        sys.stdout.flush()


if __name__=='__main__':
    main()

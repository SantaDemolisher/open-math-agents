"""Exact finite proof that every placement of 16 nonattacking rooks has >=9 distances."""
SIZE = 16
COLUMNS = (0,1,4,9,15,7,13)


def main():
    counts = [0]*(len(COLUMNS)+1)
    def visit(rows, used, distances):
        counts[len(rows)] += 1
        if len(rows)==len(COLUMNS):
            raise ValueError(f'eight-distance witness: {rows}')
        current = COLUMNS[len(rows)]
        for y in range(SIZE):
            if used & (1 << y):
                continue
            seen = distances
            for x,row in zip(COLUMNS,rows):
                seen |= 1 << ((current-x)**2+(y-row)**2)
                if seen.bit_count()>8:
                    break
            else:
                visit((*rows,y),used | (1 << y),seen)
    visit((),0,0)
    grid = [(4*i+j,4*j+3-i) for i in range(4) for j in range(4)]
    if {x for x,_ in grid}!=set(range(SIZE)) or {y for _,y in grid}!=set(range(SIZE)):
        raise ValueError('invalid placement')
    achieved = sorted({(x-u)**2+(y-v)**2 for x,y in grid for u,v in grid if (x,y)!=(u,v)})
    if len(achieved)!=9:
        raise ValueError('matching nine-distance construction failed')
    print('All placements have >=9 distances, by considering columns',COLUMNS)
    print('Prefixes with <=8 distances, by depth:',counts)
    print('Squared distances in the matching construction:',achieved)


if __name__=='__main__':
    main()

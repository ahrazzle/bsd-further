"""Verify the characteristic-three T_2 relation for level 389."""
N = 389
IDENTITY = (1, 0, 0, 1)
I = (115, 0, 0, -115)
U = (-pow(2, -1, N), 1, -3 * pow(4, -1, N), -pow(2, -1, N))


def multiply(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return tuple(x % N for x in
                 (a*e + b*g, a*f + b*h, c*e + d*g, c*f + d*h))


def act(matrix, z):
    # Use x/y, with N standing for infinity.
    a, b, c, d = matrix
    x, y = (z, 1) if z != N else (1, 0)
    den = (c*x + d*y) % N
    return (a*x + b*y) * pow(den, -1, N) % N if den else N


U_POWERS = [IDENTITY, U, multiply(U, U)]
ROTATIONS = [multiply(m, I) for m in U_POWERS]
UNITS = U_POWERS + ROTATIONS  # modulo the scalar signs
DEGREE_TWO = [tuple(x + y for x, y in zip(IDENTITY, m)) for m in ROTATIONS]


def representative(z):
    return min(act(m, z) for m in UNITS)


def neighbors(z):
    return sorted(representative(act(m, z)) for m in DEGREE_TWO)


def descending(z, previous):
    result = neighbors(z)
    result.remove(previous)
    return result


VERTICES = sorted({representative(z) for z in range(N + 1)})
assert len(VERTICES) == 66
for z in range(N + 1):
    assert neighbors(z) == neighbors(representative(z))

v0 = 0
assert representative(v0) == 0
v1, copy = descending(v0, v0)
assert v1 == copy
v2 = descending(v1, v0)
v3 = [descending(z, v1) for z in v2]
print("levels 0 to 3:", v0, v1, v2, v3)


def bit(z):
    return 1 << VERTICES.index(z)


def relation(z):
    a, b, c = neighbors(z)
    return bit(a) ^ bit(b) ^ bit(c)


# Gaussian elimination over F_2. Keep the contributing vertices as witnesses.
basis = {}
for z in VERTICES:
    row, combination = relation(z), bit(z)
    while row:
        pivot = row.bit_length()
        if pivot not in basis:
            basis[pivot] = row, combination
            break
        r, c = basis[pivot]
        row ^= r
        combination ^= c
assert len(basis) == 64

target = bit(v3[0][0]) ^ bit(v3[1][0]) ^ bit(v2[0])
row, combination = target, 0
while row:
    r, c = basis[row.bit_length()]
    row ^= r
    combination ^= c
witness = [z for z in VERTICES if bit(z) & combination]
check = 0
for z in witness:
    check ^= relation(z)
assert check == target
print("sum of adjacency rows at:", witness)
print("remaining vertices:", [z for z in VERTICES if bit(z) & check])

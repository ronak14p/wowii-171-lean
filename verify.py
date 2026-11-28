"""Rebuild the tree and verify the conjectured inequality by all-source BFS.

Copyright 2026 Ronak Patel (Avon Labs). SPDX-License-Identifier: Apache-2.0
"""
from collections import deque
from fractions import Fraction


def witness(radius=15, short_arms=24, cluster=33):
    graph = [[]]

    def append_leaf(parent):
        vertex = len(graph)
        graph.append([parent])
        graph[parent].append(vertex)
        return vertex

    def path(length):
        vertex = 0
        for _ in range(length):
            vertex = append_leaf(vertex)
        return vertex

    path(radius)
    hub = path(radius - 1)
    for _ in range(cluster):
        append_leaf(hub)
    for _ in range(short_arms):
        path(radius - 1)
    return graph


def distances(graph, source):
    row = [-1] * len(graph)
    row[source] = 0
    queue = deque([source])
    while queue:
        v = queue.popleft()
        for w in graph[v]:
            if row[w] == -1:
                row[w] = row[v] + 1
                queue.append(w)
    assert min(row) == 0
    return row


def verify():
    graph = witness()
    order = len(graph)
    assert sum(map(len, graph)) == 2 * (order - 1)
    rows = [distances(graph, v) for v in range(order)]
    diameter = max(map(max, rows))
    boundary = [v for v, row in enumerate(rows) if max(row) == diameter]
    pairs = [(v, w) for v in boundary for w in boundary if v != w]
    mean = Fraction(sum(rows[v][w] for v, w in pairs), len(pairs))
    even = max(sum(d % 2 == 0 for d in row) for row in rows)
    leaves = sum(len(neighbors) == 1 for neighbors in graph)
    assert (order, diameter, len(boundary), even, leaves) == (399, 30, 34, 216, 58)
    assert mean == Fraction(62,17)
    positive = max(sum(d > 0 and d % 2 == 0 for d in row) for row in rows)
    assert positive == 215 and (positive-1)/mean == Fraction(1819,31)
    assert (even-1)/mean == Fraction(3655,62) and leaves * mean < positive - 1
    print(f'{order} vertices, diameter {diameter}, {len(boundary)} peripheral vertices, '
          f'{leaves} leaves, {even} even-distance vertices, mean {mean}, '
          f'required leaf counts {(even-1)/mean} (including zero), {(positive-1)/mean} (positive only).')


if __name__ == '__main__':
    verify()

import cv2
import numpy as np
import pyautogui
import time
import random
import sys
import os
import math
import threading
from collections import deque
import tkinter as tk
from tkinter import messagebox
import customtkinter as ctk
import pygetwindow as gw
import pydirectinput
import win32api
import win32con
import keyboard
import mss
import shutil
import tempfile
import subprocess
import urllib.request

pyautogui.FAILSAFE = False
pydirectinput.FAILSAFE = False
pydirectinput.PAUSE = 0.0

sys.setrecursionlimit(10000)

# --- FILES ---
BBOX_FILE = "saved_bbox.txt"
SIZE_FILE = "saved_size.txt"

# --- OFFICIAL PALETTE (new AZURE .rbxl, FlowGame Settings.Colors, RGB) ---
# Snapping measured dot colors to these before pairing removes vignette/AA
# jitter: same pair snaps to the same entry, different pairs stay apart
# (their palette entries are the generator's ">= 75 RGB apart" rule).
GAME_PALETTE_RGB = [
    (217, 16, 43),    # red
    (16, 217, 16),    # green
    (16, 66, 217),    # blue
    (222, 180, 65),   # gold
    (199, 9, 189),    # purple
    (217, 111, 1),    # orange
    (255, 234, 208),  # cream/white
    (247, 111, 142),  # pink
    (90, 210, 244),   # cyan
    (62, 0, 156),     # violet (deep purple)
]
GAME_PALETTE_BGR = np.array([(b, g, r) for (r, g, b) in GAME_PALETTE_RGB],
                            dtype=float)
PALETTE_SNAP_MAX = 60.0  # closest different official pair ~101 RGB apart


def _snap_to_palette(bgr):
    """Return the official palette entry for a measured dot color, or the
    measurement itself if nothing is close enough (unknown color still
    clusters by the generic matcher)."""
    v = np.asarray(bgr, float)
    d = np.sqrt(np.sum((GAME_PALETTE_BGR - v) ** 2, axis=1))
    i = int(np.argmin(d))
    if float(d[i]) <= PALETTE_SNAP_MAX:
        return GAME_PALETTE_BGR[i]
    return v

# --- FAST SCREENSHOT ---
sct = mss.MSS()

def take_screenshot(x, y, w, h):
    monitor = {"top": y, "left": x, "width": w, "height": h}
    sct_img = sct.grab(monitor)
    return np.array(sct_img)[:, :, :3]

# --- MOVEMENT ---
# P10: drag speed tunables. Roblox samples the cursor ~every 16ms (60 FPS);
# gliding through a cell faster than that can skip it (the game never sees
# the cursor inside the cell and the path breaks). Small steps + a short
# dwell on each cell center guarantee every cell gets registered.
# Tuned to ~70ms per cell: DRAG_SETTLE must stay above one frame (~17ms).
DRAG_STEP = 6              # px per micro-step inside a drag
DRAG_STEP_DELAY = 0.003    # seconds between micro-steps
DRAG_SETTLE = 0.025        # dwell on each cell center, seconds

def smooth_move(target_x, target_y):
    start_x, start_y = win32api.GetCursorPos()
    dist = max(abs(target_x - start_x), abs(target_y - start_y))
    if dist == 0: return
    steps = max(6, int(dist / 15))
    step_x = (target_x - start_x) / steps
    step_y = (target_y - start_y) / steps
    for _ in range(steps):
        pydirectinput.moveRel(int(step_x), int(step_y))
        time.sleep(0.001)
    win32api.SetCursorPos((target_x, target_y))

def smooth_drag(target_x, target_y, abort_check=None):
    start_x, start_y = win32api.GetCursorPos()
    dist = max(abs(target_x - start_x), abs(target_y - start_y))
    if dist == 0: return
    steps = max(10, int(dist / DRAG_STEP))
    step_x = (target_x - start_x) / steps
    step_y = (target_y - start_y) / steps
    for _ in range(steps):
        if abort_check and abort_check():   # P5: stop mid-glide instantly
            return
        pydirectinput.moveRel(int(step_x), int(step_y))
        time.sleep(DRAG_STEP_DELAY)
    if abort_check and abort_check():
        return
    win32api.SetCursorPos((target_x, target_y))

# --- SOLVER (P1: head-driven pruned DFS, returns real ordered paths) ---
class FlowSolver:
    """Numberlink solver, Forsaken rules: paths fill the whole board, no
    crossing/overlap, 4-directional steps only.

    solve(grid, time_limit) -> {pair_id: [(r, c), ...]} with each path listed
    from one dot to the other (ready to drag cell by cell), or None.

    Algorithm: endpoint-driven DFS. At every step the search extends the head
    of the open pair with the fewest legal moves (forced corridors are taken
    immediately), one cell at a time. Pruning: a free cell left with no or a
    single free neighbour can only be covered by the active head; a completed
    pair triggers reachability BFS for every remaining pair plus a free-region
    check, so contradictions surface early.
    """

    @staticmethod
    def solve(grid, time_limit=5.0):
        rows = len(grid)
        cols = len(grid[0]) if rows else 0
        n = rows * cols
        if n == 0:
            return None

        endpoints = {}
        for r in range(rows):
            for c in range(cols):
                v = int(grid[r][c])
                if v != 0:
                    endpoints.setdefault(v, []).append((r, c))
        if not endpoints:
            return None
        for color, pts in endpoints.items():
            if len(pts) != 2:
                return None

        start_time = time.time()

        def check_time():
            if time.time() - start_time > time_limit:
                raise TimeoutError

        pids = sorted(endpoints)
        start_of, target_of = {}, {}
        for pid, (a, b) in endpoints.items():
            start_of[pid] = a[0] * cols + a[1]
            target_of[pid] = b[0] * cols + b[1]
        endpoint_owner = {}
        for p in pids:
            endpoint_owner[start_of[p]] = p
            endpoint_owner[target_of[p]] = p

        def neighbors(i):
            r, c = divmod(i, cols)
            out = []
            if r > 0: out.append(i - cols)
            if r < rows - 1: out.append(i + cols)
            if c > 0: out.append(i - 1)
            if c < cols - 1: out.append(i + 1)
            return out

        adj = [neighbors(i) for i in range(n)]
        used = [False] * n
        for s in (a[0] * cols + a[1] for a, _b in endpoints.values()):
            used[s] = True  # every path starts on its dot; it is used from the outset
        deg = [sum(1 for x in adj[i] if not used[x]) for i in range(n)]
        used_count = sum(used)
        path_cells = {p: [] for p in pids}
        solution = {}

        def reachable(a, b, blocked):
            seen = {a}
            dq = deque([a])
            while dq:
                cur = dq.popleft()
                if cur == b:
                    return True
                for nxt in adj[cur]:
                    if not used[nxt] and nxt not in blocked and nxt not in seen:
                        seen.add(nxt)
                        dq.append(nxt)
            return False

        def completion_feasible(open_list, heads):
            blocked = frozenset(cell for q in open_list for cell in (start_of[q], target_of[q]))
            need = 0
            for q in open_list:
                src, tgt = heads[q], target_of[q]
                if not reachable(src, tgt, blocked - {src, tgt}):
                    return False
                need += abs(src // cols - tgt // cols) + abs(src % cols - tgt % cols)
            if used_count + need > n:
                return False
            # every free region must contain an endpoint of an open pair
            seen = [False] * n
            for i in range(n):
                if used[i] or seen[i]:
                    continue
                region = [i]
                seen[i] = True
                has_ep = i in blocked
                qi = 0
                while qi < len(region):
                    cur = region[qi]
                    qi += 1
                    for nxt in adj[cur]:
                        if not used[nxt] and not seen[nxt]:
                            seen[nxt] = True
                            region.append(nxt)
                            if nxt in blocked:
                                has_ep = True
                if not has_ep:
                    return False
            return True

        def degree_scan(open_list, heads):
            """Unused cells that can no longer be covered kill the branch."""
            open_set = set(open_list)
            head_cells = [heads[q] for q in open_list]
            for x in range(n):
                if used[x]:
                    continue
                d = deg[x]
                owner = endpoint_owner.get(x)
                if d == 0:
                    if owner is None or owner not in open_set:
                        return False
                    if x == start_of[owner] and heads[owner] == x:
                        # unstarted pair sealed in: only solvable if the dots touch
                        if target_of[owner] not in adj[x]:
                            return False
                    elif heads[owner] not in adj[x]:
                        return False
                elif d == 1 and owner is None:
                    if not any(h in adj[x] for h in head_cells):
                        return False
            return True

        def candidates(q, head):
            return [c for c in adj[head]
                    if not used[c] and (c not in endpoint_owner or endpoint_owner[c] == q)]

        def dfs(open_list, heads):
            nonlocal used_count
            check_time()
            if not open_list:
                if used_count != n:
                    return False
                for p in pids:
                    solution[p] = [start_of[p]] + path_cells[p]
                return True
            # extend the most constrained head first; a forced move can't be beaten
            best_p, best_cands = None, None
            for q in open_list:
                cands = candidates(q, heads[q])
                if not cands:
                    return False
                if best_cands is None or len(cands) < len(best_cands):
                    best_p, best_cands = q, cands
                    if len(cands) == 1:
                        break
            t = target_of[best_p]
            open_set_own = set(open_list)
            best_cands.sort(key=lambda c: abs(c // cols - t // cols) + abs(c % cols - t % cols))
            head0 = heads[best_p]
            for c in best_cands:
                used[c] = True
                used_count += 1
                for x in adj[c]:
                    if not used[x]:
                        deg[x] -= 1
                path_cells[best_p].append(c)
                if c == t:
                    open2 = [q for q in open_list if q != best_p]
                    if not open2:
                        if used_count == n:
                            for p in pids:
                                solution[p] = [start_of[p]] + path_cells[p]
                            return True
                    else:
                        if completion_feasible(open2, heads) and degree_scan(open2, heads) \
                                and dfs(open2, heads):
                            return True
                else:
                    # a free neighbour with zero free neighbours is only reachable
                    # through the active head or a sealed-in touching pair
                    dead = False
                    for x in adj[c]:
                        if used[x] or deg[x] != 0 or x == t:
                            continue
                        o = endpoint_owner.get(x)
                        alive = False
                        if o is not None and o in open_set_own:
                            if x == start_of[o] and heads[o] == x:
                                alive = target_of[o] in adj[x]
                            else:
                                alive = heads[o] in adj[x]
                        if not alive:
                            dead = True
                            break
                    if not dead:
                        heads[best_p] = c
                        if dfs(open_list, heads):
                            return True
                        heads[best_p] = head0
                path_cells[best_p].pop()
                for x in adj[c]:
                    if not used[x]:
                        deg[x] += 1
                used[c] = False
                used_count -= 1
            return False

        heads = dict(start_of)
        open_all = list(pids)
        try:
            if completion_feasible(open_all, heads) and degree_scan(open_all, heads) \
                    and dfs(open_all, heads):
                out = {}
                for p in pids:
                    path = solution[p]
                    out[p] = [(i // cols, i % cols) for i in path]
                return out
        except TimeoutError:
            return None
        except RecursionError:
            return None
        return None

# --- BOARD DETECTION (P2, P7, P8: rebuilt against real Samsaken captures) ---
# What the game actually draws (verified on screenshots + the decompiled
# Generator/FlowGame source):
#   * a thin, grunge-broken white border around a near-black interior, on a
#     bright saturated map (a dark UI panel may sit flush against the board)
#   * round dots, diameter ~ 0.5-0.6 of a cell, one solid Color3 per pair,
#     with a white number printed on top of each dot
#   * pair colors >= 75 RGB apart (Generator.GenerateColor guarantees it)
# So: locate the board via its dark interior (candidates are validated by
# fitting dots), find dots as scale-free round blobs, take each dot's median
# color from eroded non-text pixels, and match pairs in RGB + chromaticity.

def _find_board(img):
    """Board-interior candidates, best first. Returns [((x, y, w, h), source)]."""
    out = []
    hsv = cv2.cvtColor(img, cv2.COLOR_BGR2HSV)
    # 1) big near-black square = board interior; survives a broken grunge
    #    border, and bright map pixels stay out of the mask. The aspect guard
    #    rejects the tall dark UI panel that sits flush against the board.
    dark = cv2.inRange(hsv, np.array([0, 0, 0]), np.array([180, 255, 60]))
    cnts, _ = cv2.findContours(dark, cv2.RETR_EXTERNAL, cv2.CHAIN_APPROX_SIMPLE)
    cands = []
    for cnt in cnts:
        bx, by, bw, bh = cv2.boundingRect(cnt)
        if bw < 150 or bh < 150:
            continue
        if 0.85 < float(bw) / bh < 1.15:
            cands.append((bw * bh, (bx, by, bw, bh)))
    if cands:
        cands.sort(reverse=True)
        out.append((cands[0][1], "dark"))
    # 2) white border ring fallback (close() bridges the grunge gaps; the
    #    saturation bound keeps bright but colored dots out of the mask)
    whiteish = cv2.inRange(hsv, np.array([0, 0, 170]), np.array([180, 70, 255]))
    whiteish = cv2.morphologyEx(whiteish, cv2.MORPH_CLOSE, np.ones((15, 15), np.uint8))
    cnts, _ = cv2.findContours(whiteish, cv2.RETR_EXTERNAL, cv2.CHAIN_APPROX_SIMPLE)
    best, best_a = None, 0
    for cnt in cnts:
        bx, by, bw, bh = cv2.boundingRect(cnt)
        if bw < 150 or bh < 150:
            continue
        if 0.8 < float(bw) / bh < 1.2 and bw * bh > best_a:
            best_a, best = bw * bh, (bx, by, bw, bh)
    if best:
        bx, by, bw, bh = best
        mx, my = int(bw * 0.02), int(bh * 0.02)
        out.append(((bx + mx, by + my, bw - mx * 2, bh - my * 2), "border"))
    return out

def _colors_match(bgr_a, bgr_b):
    """Same pair = the same Color3 on screen; different pairs are >= 75 RGB
    apart in the generator. Measured on real captures: same-pair distance ~0,
    closest different pair ~101. Chromaticity ignores brightness (vignette)."""
    a = np.asarray(bgr_a, float)
    b = np.asarray(bgr_b, float)
    if float(np.sqrt(np.sum((a - b) ** 2))) >= 50:
        return False
    ca = a / max(float(np.sum(a)), 1.0)
    cb = b / max(float(np.sum(b)), 1.0)
    return float(np.sqrt(np.sum((ca - cb) ** 2))) < 0.11

def _find_dots(board_img):
    """Grid-independent round-dot finder. Two passes: first excluding the
    white digit pixels (cleaner colors), then including them so a white dot
    whose pixels are mostly number is still found; overlapping blobs dedupe."""
    bh_, bw_ = board_img.shape[:2]
    board_area = float(bw_ * bh_)
    hsv = cv2.cvtColor(board_img, cv2.COLOR_BGR2HSV)
    mask_colored = cv2.inRange(hsv, np.array([0, 95, 70]), np.array([180, 255, 255]))
    mask_light = cv2.inRange(hsv, np.array([0, 0, 150]), np.array([180, 95, 255]))
    mask_dot = cv2.bitwise_or(mask_colored, mask_light)
    mask_text = cv2.inRange(hsv, np.array([0, 0, 220]), np.array([180, 30, 255]))
    kernel = np.ones((3, 3), np.uint8)

    def round_blobs(mask):
        m = cv2.morphologyEx(mask, cv2.MORPH_OPEN, kernel)
        cnts, _ = cv2.findContours(m, cv2.RETR_EXTERNAL, cv2.CHAIN_APPROX_SIMPLE)
        out = []
        for cnt in cnts:
            area = cv2.contourArea(cnt)
            if area < max(150.0, board_area * 0.0004) or area > board_area * 0.06:
                continue
            bx, by, bw2, bh2 = cv2.boundingRect(cnt)
            if bh2 == 0 or not (0.5 < float(bw2) / bh2 < 2.0):
                continue
            perim = cv2.arcLength(cnt, True)
            circ = (4 * math.pi * area / (perim * perim)) if perim > 0 else 0.0
            if circ < 0.45:   # dots are round; wire corners and lines are not
                continue
            out.append((cnt, area, (bx, by, bw2, bh2)))
        return out

    def keep_dot_scale(pl):
        # scale-free window around the median blob: kills map junk without
        # knowing the grid size
        if len(pl) < 4:
            return pl
        med = float(np.median([a for _c, a, _r in pl]))
        return [t for t in pl if 0.15 * med <= t[1] <= 4.0 * med]

    def median_color(cnt, area):
        blob = np.zeros((bh_, bw_), np.uint8)
        cv2.drawContours(blob, [cnt], -1, 255, -1)
        core = cv2.bitwise_and(blob, cv2.bitwise_not(mask_text))
        if np.count_nonzero(core) < area * 0.2:
            core = blob
        core = cv2.erode(core, np.ones((5, 5), np.uint8))
        px = board_img[core > 0]
        if px.size == 0:
            px = board_img[blob > 0]
        return np.median(px, axis=0)

    def overlaps(rect, rects):
        ax, ay, aw, ah = rect
        for bx, by, bw2, bh2 in rects:
            if ax < bx + bw2 and bx < ax + aw and ay < by + bh2 and by < ay + ah:
                return True
        return False

    dots = []
    taken = []
    for cnt, area, rect in keep_dot_scale(round_blobs(
            cv2.bitwise_and(mask_dot, cv2.bitwise_not(mask_text)))):
        dots.append((cnt, area, rect, median_color(cnt, area)))
        taken.append(rect)
    for cnt, area, rect in keep_dot_scale(round_blobs(mask_dot)):
        if overlaps(rect, taken):
            continue
        dots.append((cnt, area, rect, median_color(cnt, area)))
        taken.append(rect)

    out = []
    for cnt, area, rect, bgr in dots:
        M = cv2.moments(cnt)
        if M["m00"] == 0:
            continue
        out.append({"cx": M["m10"] / M["m00"], "cy": M["m01"] / M["m00"],
                    "bgr": bgr, "area": area})
    return out

def _cluster_pairs(dots):
    """First-seen greedy clustering with the calibrated matcher. Measured
    colors are snapped to the official Settings.Colors palette first (P12),
    so render jitter can't split one pair or merge look-alike pairs.
    Returns the number of distinct pair colors."""
    table = []
    for d in dots:
        d["bgr"] = _snap_to_palette(d["bgr"])
        pid = 0
        for i, tab in enumerate(table):
            if _colors_match(d["bgr"], tab):
                pid = i + 1
                break
        if pid == 0:
            table.append(d["bgr"])
            pid = len(table)
        d["pair"] = pid
    return len(table)

def _fit_axis(vals, k, extent):
    """RANSAC grid fit for one axis: hypothesise (origin, pitch) from pairs of
    dot coordinates so the grid follows the dots, not the board bbox. A bbox
    padded with the art around the board is ~8% oversized, which pushed the
    uniform division up to 30px off at the outer columns (real failure:
    '14 dots found but they do not fit a consistent grid' on a perfect board).
    Returns (origin, pitch, inliers, sse) of the best hypothesis or None."""
    n = len(vals)
    if n < 2 or k < 2:
        return None
    vals = sorted(vals)   # dots arrive in contour order; pairs need ascending
    min_pitch = 20.0   # blobs are >= ~14px wide, so two dot centers never sit closer
    pitches = set()
    for i in range(n):
        for j in range(i + 1, n):
            d = vals[j] - vals[i]
            if d < min_pitch:
                continue
            for m in range(1, k):   # d spans m pitch steps between two dots
                p = d / m
                if min_pitch <= p <= extent * 1.05:
                    pitches.add(round(p * 2.0) / 2.0)
    best = None
    for p in sorted(pitches):
        tol = max(6.0, 0.22 * p)
        target = (extent - k * p) / 2.0   # origin if the grid is centered in the bbox
        origins = set()
        for v in vals:
            for idx in range(k):
                o = v - (idx + 0.5) * p
                # the fitted grid must sit ON the board: keep o within ~10%
                # padding of the board bbox
                if o < -0.10 * extent or o + k * p > extent * 1.10:
                    continue
                origins.add(round(o * 2.0) / 2.0)
        for o in origins:
            inl, sse = 0, 0.0
            for v in vals:
                idx = int(round((v - o) / p - 0.5))
                if 0 <= idx < k:
                    e = abs(v - (o + (idx + 0.5) * p))
                    if e <= tol:
                        inl += 1
                        sse += e * e
            asym = abs(o - target)
            # origins one full pitch apart fit equally well (grid shifted a
            # column), so equal-inlier hypotheses are decided by how centered
            # the grid sits in the board bbox - the board frame (dark interior
            # / white ring) is centered on the grid by construction
            if inl >= max(3, n - 2) and (best is None or (inl, -asym, -sse) > (best[2], -best[4], -best[3])):
                best = (o, p, inl, sse, asym)
                if inl == n and asym < 2.0:
                    return best   # perfect and board-centered: cannot be beaten
    return best

def _assign_grid(dots, k, w, h):
    """Place dots into a k x k grid. Returns (grid, cells, err, margin, asym,
    fit) or None, with fit = (ox, oy, cell_w, cell_h) in bbox coordinates so
    cell_center() maps cells to the REAL fitted grid, not the bbox division.
    Fast path: uniform division of the board bbox (unchanged; exact when the
    bbox is the real grid area). Fallback: fit origin+pitch to the dot cloud
    (up to 2 junk dots dropped), so a bbox padded with surrounding art can not
    skew the grid. margin = unused edge rows/cols (a true k board has dots
    reaching its edges), asym = how far the fitted grid sits from the center
    of the board bbox - together these reject a wrong grid size (e.g. 7x7
    read over a 6x6 board)."""
    cell_w, cell_h = w / k, h / k
    lim = 0.15 * max(cell_w, cell_h)
    cells, err, asym = {}, 0.0, 0.0
    ok = True
    for d in dots:
        col = int(d["cx"] / cell_w)
        row = int(d["cy"] / cell_h)
        if not (0 <= col < k and 0 <= row < k):
            ok = False
            break
        if (row, col) in cells:
            ok = False
            break
        e = math.hypot(d["cx"] - (col + 0.5) * cell_w, d["cy"] - (row + 0.5) * cell_h)
        if e > lim:
            ok = False
            break
        cells[(row, col)] = d
        err += e

    if ok:
        fit = (0.0, 0.0, cell_w, cell_h)
    else:
        # fallback: derive the grid from the dots themselves
        fx = _fit_axis([d["cx"] for d in dots], k, w)
        fy = _fit_axis([d["cy"] for d in dots], k, h)
        if fx is None or fy is None:
            return None
        ox, px = fx[0], fx[1]
        oy, py = fy[0], fy[1]
        lim2 = max(6.0, 0.30 * min(px, py))
        scored = []
        for d in dots:
            col = int(round((d["cx"] - ox) / px - 0.5))
            row = int(round((d["cy"] - oy) / py - 0.5))
            if not (0 <= col < k and 0 <= row < k):
                continue
            e = math.hypot(d["cx"] - (ox + (col + 0.5) * px),
                           d["cy"] - (oy + (row + 0.5) * py))
            if e <= lim2:
                scored.append((e, row, col, d))
        scored.sort(key=lambda t: t[0])   # closest to a center first
        if len(scored) < max(4, len(dots) - 2):
            return None
        cells, err = {}, 0.0
        for e, row, col, d in scored:
            if (row, col) in cells:
                continue   # keep the closer dot, drop the duplicate
            cells[(row, col)] = d
            err += e
        if len(cells) < max(4, len(dots) - 2):
            return None
        asym = fx[4] + fy[4]
        fit = (ox, oy, px, py)

    cols = sorted({c for (_r, c) in cells})
    rows = sorted({r for (r, _c) in cells})
    margin = cols[0] + (k - 1 - cols[-1]) + rows[0] + (k - 1 - rows[-1])
    grid = [[0] * k for _ in range(k)]
    for (row, col), d in cells.items():
        grid[row][col] = d["pair"]
    return grid, cells, err, margin, asym, fit

def _choose_grid(dots, w, h, grid_size):
    """Score every grid size (manual size first in the tie-break) and keep the
    best-aligned fit. Order: fewest dots dropped (a squished wrong-size fit
    must discard or mismeasure dots), then smallest total error, then the grid
    most centered in the board bbox (splits same-pitch fits one pitch apart),
    then fewest unused edge rows/cols. Scoring all sizes (instead of letting
    the manual size hard-win) is what makes the dot-cloud fallback safe when
    the saved size is wrong for the board. Returns (k, grid, cells, fit)."""
    order = []
    gs = int(grid_size) if grid_size else None
    if gs and gs >= 2 and w >= gs and h >= gs:
        order.append(gs)
    for k in range(4, 10):
        if k not in order and w >= k and h >= k:
            order.append(k)
    best = None
    for k in order:
        res = _assign_grid(dots, k, w, h)
        if res is None:
            continue
        drops = len(dots) - len(res[1])
        key = (drops, res[2], res[4], res[3], 0 if k == gs else 1)
        if best is None or key < best[0]:
            best = (key, (k, res[0], res[1], res[5]))
    return best[1] if best else None

def detect_board(img, grid_size):
    """Read the puzzle inside a screenshot of the selected area.

    Returns (raw_grid, dot_coords, debug_img, geom):
      raw_grid    2D int list, 0 = empty cell, 1..n = pair id (None on failure)
      dot_coords  {(r, c): (px, py)} dot centers in img coordinates
      debug_img   annotated copy of img
      geom        dict with board offsets and cell sizes; geom["info"] carries
                  {"dots", "board", "grid", "auto"} for the log messages
    """
    ih, iw = img.shape[:2]
    mx, my = int(iw * 0.03), int(ih * 0.03)
    candidates = _find_board(img)
    candidates.append(((mx, my, iw - mx * 2, ih - my * 2), "margins"))

    debug_img = img.copy()
    best_fail = None   # (n_dots, geom, source) - most informative failure
    for (x_off, y_off, w, h), source in candidates:
        info = {"dots": 0, "board": source, "grid": None, "auto": False}
        geom = {"x": x_off, "y": y_off, "w": w, "h": h, "info": info}
        if w < 120 or h < 120:
            continue
        board_img = img[y_off:y_off + h, x_off:x_off + w]
        dots = _find_dots(board_img)
        info["dots"] = len(dots)
        for d in dots:
            px, py = int(x_off + d["cx"]), int(y_off + d["cy"])
            col = tuple(int(v) for v in d["bgr"])
            cv2.circle(debug_img, (px, py), 3, (0, 255, 0), -1)
            cv2.rectangle(debug_img, (px - 6, py - 16), (px + 6, py - 4), col, -1)
        cv2.rectangle(debug_img, (x_off, y_off), (x_off + w, y_off + h), (255, 128, 0), 2)
        if not dots:
            if best_fail is None or best_fail[0] < 0:
                best_fail = (0, geom, source)
            continue

        _cluster_pairs(dots)
        chosen = _choose_grid(dots, w, h, grid_size)
        if chosen is None:
            if best_fail is None or best_fail[0] < len(dots):
                best_fail = (len(dots), geom, source)
            continue

        k, grid, cells, fit = chosen
        info["grid"] = k
        info["auto"] = bool(grid_size) and k != int(grid_size)
        ox_f, oy_f, cell_w, cell_h = fit
        geom.update({"ox": ox_f, "oy": oy_f, "cell_w": cell_w, "cell_h": cell_h})
        dot_coords = {}
        for (row, col), d in cells.items():
            dot_coords[(row, col)] = (int(x_off + d["cx"]), int(y_off + d["cy"]))
        for i in range(1, k):
            cv2.line(debug_img, (x_off + int(ox_f + i * cell_w), y_off),
                     (x_off + int(ox_f + i * cell_w), y_off + h), (0, 0, 255), 2)
            cv2.line(debug_img, (x_off, y_off + int(oy_f + i * cell_h)),
                     (x_off + w, y_off + int(oy_f + i * cell_h)), (0, 0, 255), 2)
        return grid, dot_coords, debug_img, geom

    if best_fail is not None:
        return None, None, debug_img, best_fail[1]
    return None, None, debug_img, {"x": 0, "y": 0, "w": iw, "h": ih,
                                   "info": {"dots": 0, "board": "none",
                                            "grid": None, "auto": False}}

def cell_center(geom, r, c):
    return (int(geom["x"] + geom.get("ox", 0.0) + (c + 0.5) * geom["cell_w"]),
            int(geom["y"] + geom.get("oy", 0.0) + (r + 0.5) * geom["cell_h"]))

def draw_solution(debug_img, solution, dot_coords, geom):
    out = debug_img.copy()
    palette = [(0, 255, 255), (255, 0, 255), (0, 255, 0), (255, 255, 0),
               (0, 128, 255), (255, 0, 0), (0, 255, 128), (128, 0, 255)]
    for pair_id, path in solution.items():
        pts = [dot_coords[cell] if cell in dot_coords else cell_center(geom, *cell)
               for cell in path]
        cv2.polylines(out, [np.array(pts, np.int32)], False,
                      palette[(pair_id - 1) % len(palette)], 3)
    return out

def route_dirs(path):
    step = {(0, 1): "R", (0, -1): "L", (1, 0): "D", (-1, 0): "U"}
    return " ".join(step[(r2 - r1, c2 - c1)]
                    for (r1, c1), (r2, c2) in zip(path, path[1:]))

# --- UI FOR SELECTION ---
class ScreenSelector:
    def __init__(self, parent, callback):
        self.parent = parent
        self.callback = callback
        self.start_x = None
        self.start_y = None
        self.rect = None

        self.top = tk.Toplevel(parent)
        self.top.attributes("-alpha", 0.3)
        self.top.attributes("-fullscreen", True)
        self.top.config(cursor="cross")
        self.top.configure(bg="black")

        self.canvas = tk.Canvas(self.top, cursor="cross", bg="black", highlightthickness=0)
        self.canvas.pack(fill="both", expand=True)

        self.canvas.bind("<ButtonPress-1>", self.on_button_press)
        self.canvas.bind("<B1-Motion>", self.on_move_press)
        self.canvas.bind("<ButtonRelease-1>", self.on_button_release)

    def on_button_press(self, event):
        self.start_x = event.x
        self.start_y = event.y
        self.rect = self.canvas.create_rectangle(self.start_x, self.start_y, 1, 1, outline='red', width=3)

    def on_move_press(self, event):
        cur_x, cur_y = (event.x, event.y)
        self.canvas.coords(self.rect, self.start_x, self.start_y, cur_x, cur_y)

    def on_button_release(self, event):
        end_x, end_y = (event.x, event.y)
        x1, y1 = min(self.start_x, end_x), min(self.start_y, end_y)
        x2, y2 = max(self.start_x, end_x), max(self.start_y, end_y)

        self.top.destroy()
        self.callback(x1, y1, x2, y2)

# --- MAIN APPLICATION ---
class BotApp(ctk.CTk):
    def __init__(self):
        super().__init__()
        self.title("Generator Solver 3000")
        self.geometry("450x650")

        ctk.set_appearance_mode("dark")
        ctk.set_default_color_theme("blue")

        self.is_running = False
        self.panic = threading.Event()
        self.grid_size = 7  # P3: current Forsaken boards are 7x7
        self.saved_bbox = None

        self.title_label = ctk.CTkLabel(self, text="Generator Solver 3000", font=("Arial", 22, "bold"))
        self.title_label.pack(pady=(20, 10))

        self.status_frame = ctk.CTkFrame(self, fg_color="transparent")
        self.status_frame.pack(pady=5)
        self.status_label = ctk.CTkLabel(self.status_frame, text="No scheme saved", text_color="#ff5555", font=("Arial", 14, "bold"))
        self.status_label.pack()

        self.btn_select = ctk.CTkButton(self, text="1. Select Puzzle", command=self.start_selection, height=40, fg_color="#555555")
        self.btn_select.pack(pady=10)

        self.btn_solve = ctk.CTkButton(self, text="2. Solve Puzzle (F8)", command=self.solve_current, height=40, font=("Arial", 14, "bold"), fg_color="#2b712b")
        self.btn_solve.pack(pady=5)

        self.size_frame = ctk.CTkFrame(self, fg_color="transparent")
        self.size_frame.pack(pady=5)
        ctk.CTkLabel(self.size_frame, text="Grid Size:").pack(side="left", padx=5)
        self.size_entry = ctk.CTkEntry(self.size_frame, width=50)
        self.size_entry.insert(0, str(self.grid_size))
        self.size_entry.pack(side="left")

        self.auto_solve_var = ctk.StringVar(value="off")
        self.auto_switch = ctk.CTkSwitch(self, text="Auto Solver", command=self.toggle_auto_solve, variable=self.auto_solve_var, onvalue="on", offvalue="off")
        self.auto_switch.pack(pady=15)

        self.log_box = ctk.CTkTextbox(self, width=400, height=300, font=("Consolas", 12))
        self.log_box.pack(pady=10)
        self.log_box.insert("0.0", "Attention:\n"
                                    "Select the puzzle WITH the white border.\n"
                                    "F8 = solve once. F9 = PANIC (release mouse, stop).\n"
                                    "Auto Solver watches the selected area for a new puzzle.\n\n")
        self.log_box.configure(state="disabled")

        keyboard.add_hotkey('f8', lambda: self.after(0, self.solve_current))
        keyboard.add_hotkey('f9', lambda: self.after(0, self._panic))  # P5
        self.load_saved()

    def log(self, message):
        try:
            self.after(0, self._log_ui, message)
        except Exception:
            pass

    def _log_ui(self, message):
        try:
            self.log_box.configure(state="normal")
            self.log_box.insert("end", f"> {message}\n")
            self.log_box.see("end")
            self.log_box.configure(state="disabled")
        except Exception:
            pass

    def set_status(self, text, color):
        try:
            self.after(0, lambda: self.status_label.configure(text=text, text_color=color))
        except Exception:
            pass

    def _panic(self):
        self.panic.set()
        try:
            pydirectinput.mouseUp(button='left')
            win32api.mouse_event(win32con.MOUSEEVENTF_LEFTUP, 0, 0, 0, 0)
        except Exception:
            pass
        self.log("PANIC - mouse released, bot stopped.")
        self.set_status("Stopped (F9)", "#ff5555")

    def load_saved(self):
        if os.path.exists(BBOX_FILE) and os.path.exists(SIZE_FILE):
            try:
                with open(BBOX_FILE, "r") as f:
                    parts = f.read().split(",")
                    self.saved_bbox = tuple(int(x) for x in parts)
                with open(SIZE_FILE, "r") as f:
                    self.grid_size = max(2, min(12, int(f.read().strip())))
                    self.size_entry.delete(0, 'end')
                    self.size_entry.insert(0, str(self.grid_size))
            except ValueError:
                self.log("Saved scheme file is corrupted, ignoring it.")
                self.saved_bbox = None
                return

            if self.saved_bbox[2] > 0 and self.saved_bbox[3] > 0:
                self.set_status("Scheme saved", "#55ff55")

    def start_selection(self):
        self.log("Select the puzzle WITH the white border.")
        self.withdraw()
        time.sleep(0.2)
        ScreenSelector(self, self.on_selection_done)

    def on_selection_done(self, x1, y1, x2, y2):
        self.deiconify()
        w, h = x2 - x1, y2 - y1

        if w < 50 or h < 50:
            self.log("Error: Selection too small.")
            return

        try:
            size = int(self.size_entry.get())
        except ValueError:
            self.log("Error: grid size must be a number.")
            return
        self.grid_size = max(2, min(12, size))
        self.saved_bbox = (x1, y1, w, h)

        with open(BBOX_FILE, "w") as f:
            f.write(f"{x1},{y1},{w},{h}")
        with open(SIZE_FILE, "w") as f:
            f.write(str(self.grid_size))

        self.set_status("Scheme saved", "#55ff55")
        self.log(f"Scheme saved: {x1}, {y1}, {w}, {h}. Grid: {self.grid_size}x{self.grid_size}")

    def toggle_auto_solve(self):
        if self.auto_solve_var.get() == "on":
            self.panic.clear()
            self.log("Auto Solver turned ON.")
            self.set_status("Scanning...", "#ffaa00")
            threading.Thread(target=self._auto_solve_loop, daemon=True).start()
        else:
            self.log("Auto Solver turned OFF.")
            self.set_status("Idle", "#555555")

    def _auto_solve_loop(self):
        try:
            while self.auto_solve_var.get() == "on":
                if self.panic.is_set():
                    self.log("Panic stop - Auto Solver turned off.")
                    self.panic.clear()
                    self.after(0, lambda: self.auto_solve_var.set("off"))
                    break
                if self.is_running or self.saved_bbox is None:
                    time.sleep(0.5)
                    continue

                if self.is_puzzle_visible():
                    self.log("Puzzle found. Starting solve.")
                    self.solve_current()
                    time.sleep(3.0)
                else:
                    time.sleep(0.5)
        except Exception as e:
            self.log(f"Critical error: {e}")
            self.is_running = False
            self.set_status("Error", "#ff5555")

    def is_puzzle_visible(self):
        """P4: needs a dark board center AND actual colored dot pixels, so a
        dark map corner no longer triggers a solve."""
        if self.saved_bbox is None:
            return False
        x, y, w, h = self.saved_bbox
        if w <= 0 or h <= 0:
            return False
        try:
            img = take_screenshot(x, y, w, h)
            cy, cx = h // 2, w // 2
            center = img[max(0, cy - 5):cy + 5, max(0, cx - 5):cx + 5]
            if center.size == 0 or np.mean(center) >= 50:
                return False
            small = cv2.resize(img, (96, 96), interpolation=cv2.INTER_AREA)
            hsv = cv2.cvtColor(small, cv2.COLOR_BGR2HSV)
            colored = cv2.inRange(hsv, np.array([0, 100, 70]), np.array([180, 255, 255]))
            return int(np.count_nonzero(colored)) > 90
        except Exception:
            return False

    def solve_current(self):
        if self.saved_bbox is None:
            self.log("Error: select the puzzle area first.")
            return
        if self.saved_bbox[2] <= 0 or self.saved_bbox[3] <= 0:
            self.log("Error: saved area is empty.")
            return
        if self.is_running: return

        self.is_running = True  # P6: reset happens in _run_solve's finally only
        self.set_status("Solving...", "#55ff55")
        threading.Thread(target=self._run_solve, daemon=True).start()

    def _run_solve(self):
        self.log("Taking screenshot and scanning...")
        try:
            self.panic.clear()
            x, y, w, h = self.saved_bbox
            img = take_screenshot(x, y, w, h)

            raw_grid, dot_coords, debug_img, geom = detect_board(img, self.grid_size)
            info = (geom or {}).get("info", {})
            if raw_grid is None:
                if debug_img is not None:
                    cv2.imwrite("debug_board.png", debug_img)
                n = info.get("dots", 0)
                if n == 0:
                    self.log("No dots detected - puzzle not on screen or the "
                             "selection misses the board. Re-select the puzzle "
                             "WITH the white border.")
                elif info.get("grid") is None:
                    self.log(f"Recognition error: {n} dots found but they do not "
                             f"fit a consistent grid (tried {self.grid_size}x{self.grid_size} "
                             "and auto 4x4-9x9). Check the grid size setting and that "
                             "the whole board is inside the selection.")
                else:
                    self.log("Board too small for detection.")
                self.set_status("Recognition error", "#ff5555")
                return False

            self.log(f"Board located via '{info.get('board')}' bbox, "
                     f"{info.get('dots')} dots, grid {info.get('grid')}x{info.get('grid')}.")
            if info.get("auto"):
                self.log(f"Grid size auto-corrected to {info['grid']}x{info['grid']} "
                         f"(saved setting: {self.grid_size}x{self.grid_size}).")

            self.log("Detected grid:")
            for row in raw_grid:
                self.log(str([int(v) for v in row]))

            counts = {}
            for row in raw_grid:
                for v in row:
                    if v != 0:
                        counts[v] = counts.get(v, 0) + 1

            bad_colors = [c for c, count in counts.items() if count != 2]
            if bad_colors:
                self.log(f"Recognition error. Colors {bad_colors} found not 2 times.")
                self.set_status("Recognition error", "#ff5555")
                cv2.imwrite("debug_board.png", debug_img)
                return False

            solve_t0 = time.time()
            solution = FlowSolver.solve(raw_grid, time_limit=8.0)
            if not solution:
                self.log("Solution not found (no solution or solver timed out).")
                self.set_status("No solution", "#ff5555")
                cv2.imwrite("debug_board.png", debug_img)
                return False
            self.log(f"Solved in {time.time() - solve_t0:.2f}s. Drawing lines...")

            cv2.imwrite("debug_board.png", draw_solution(debug_img, solution, dot_coords, geom))

            try:
                windows = gw.getWindowsWithTitle('Roblox')
                if windows:
                    windows[0].activate()
                    time.sleep(0.2)
            except Exception:
                pass

            for color_id, path in solution.items():
                if self.panic.is_set():
                    break
                start_cell, end_cell = path[0], path[-1]
                start_x, start_y = dot_coords.get(start_cell) or cell_center(geom, *start_cell)
                end_x, end_y = dot_coords.get(end_cell) or cell_center(geom, *end_cell)

                start_x += x + random.randint(-2, 2)
                start_y += y + random.randint(-2, 2)
                end_x += x + random.randint(-2, 2)
                end_y += y + random.randint(-2, 2)

                pydirectinput.mouseUp(button='left')
                win32api.mouse_event(win32con.MOUSEEVENTF_LEFTUP, 0, 0, 0, 0)
                time.sleep(0.02)

                smooth_move(start_x, start_y)
                time.sleep(0.02)

                pydirectinput.mouseDown(button='left')
                time.sleep(0.03)
                pydirectinput.moveRel(random.randint(2, 4), random.randint(2, 4))
                time.sleep(0.01)

                aborted = False
                for (r, c) in path[1:-1]:
                    if self.panic.is_set():  # P5: stop mid-drag
                        aborted = True
                        break
                    target_x, target_y = cell_center(geom, r, c)
                    # P10: abort_check stops the glide itself on F9; the dwell
                    # makes the game register this cell before moving on
                    smooth_drag(target_x + x, target_y + y, self.panic.is_set)
                    time.sleep(DRAG_SETTLE)

                if not aborted:
                    if self.panic.is_set():
                        aborted = True
                    else:
                        smooth_drag(end_x, end_y, self.panic.is_set)
                        time.sleep(DRAG_SETTLE)

                pydirectinput.mouseUp(button='left')
                win32api.mouse_event(win32con.MOUSEEVENTF_LEFTUP, 0, 0, 0, 0)
                time.sleep(0.05)

                if aborted:
                    self.log("Drag aborted (F9) - mouse released.")
                    break
                self.log(f"Pair {color_id}: {route_dirs(path)}")

            if self.panic.is_set():
                self.set_status("Stopped (F9)", "#ff5555")
            else:
                self.log("Done.")
                self.set_status("Done", "#55ff55")
            return True
        except Exception as e:
            self.log(f"Error: {e}")
            self.set_status("Error", "#ff5555")
            return False
        finally:
            self.is_running = False


# --- SELF-UPDATER (built-in, P13) ------------------------------------------
# Every start: fetch version.real from the repo, compare strictly (even one
# letter counts) with version.txt next to this program. version.txt is
# created on first open with the then-current version and never changes by
# itself; only a successful update rewrites it. On mismatch the GUI asks
# "New version detected..."; only on yes: record our path into %TEMP%,
# copy this file to %TEMP% as a detached stage-2 updater, exit. Stage 2
# waits for this process, renames the old file to .bak, downloads the new
# build from the repo, rewrites version.txt and restarts the macro.

UPDATE_VERSION_URL = ("https://raw.githubusercontent.com/Forsakenedxd/"
                      "ForsakenGeneratorMacro/main/version.real")
UPDATE_PROGRAM_URL = ("https://raw.githubusercontent.com/Forsakenedxd/"
                      "ForsakenGeneratorMacro/main/Forsakengen.py")
UPDATE_VERSION_FILE = "version.txt"
UPDATE_PATH_FILE = "update_path.txt"
UPDATE_TMP_NAME = "Forsakengen_selfupdate_tmp"
UPDATE_LOG_FILE = "Forsakengen_update_log.txt"


def _upd_log(msg):
    """Append to a log in %TEMP% — update runs are invisible, so failures
    must not be silent."""
    try:
        with open(os.path.join(tempfile.gettempdir(), UPDATE_LOG_FILE),
                  "a", encoding="utf-8") as f:
            f.write("[%.1f] %s\n" % (time.time() % 100000, msg))
    except OSError:
        pass


def _upd_app_path():
    if getattr(sys, "frozen", False):
        return os.path.abspath(sys.executable)
    return os.path.abspath(__file__)


def _upd_fetch_text(url):
    req = urllib.request.Request(
        url, headers={"User-Agent": "ForsakengenUpdate/1.0"})
    with urllib.request.urlopen(req, timeout=10) as resp:
        return resp.read().decode("utf-8", "replace").strip()


def _upd_version_path():
    return os.path.join(os.path.dirname(_upd_app_path()), UPDATE_VERSION_FILE)


def _upd_ensure_local():
    """version.txt: created on first open only, read afterwards."""
    path = _upd_version_path()
    try:
        with open(path, "r", encoding="utf-8") as f:
            local = f.read().strip()
        if local:
            return local
    except OSError:
        pass
    try:
        local = _upd_fetch_text(UPDATE_VERSION_URL)
    except Exception:
        return None
    try:
        with open(path, "w", encoding="utf-8") as f:
            f.write(local)
    except OSError:
        pass
    return local


def _upd_pid_alive(pid):
    """Non-lethal process check (os.kill(pid, 0) TERMINATES on Windows)."""
    if pid <= 0:
        return False
    if sys.platform == "win32":
        try:
            import ctypes
            handle = ctypes.windll.kernel32.OpenProcess(
                0x1000, False, int(pid))   # PROCESS_QUERY_LIMITED_INFORMATION
            if not handle:
                return False
            ctypes.windll.kernel32.CloseHandle(handle)
            return True
        except Exception:
            return False
    try:
        os.kill(int(pid), 0)
        return True
    except OSError:
        return False


def _upd_silent_kwargs():
    """Popen kwargs: fully background — no console window, no output."""
    kw = {"close_fds": True,
          "stdout": subprocess.DEVNULL, "stderr": subprocess.DEVNULL,
          "stdin": subprocess.DEVNULL}
    if sys.platform == "win32":
        kw["creationflags"] = getattr(subprocess, "DETACHED_PROCESS", 0) | \
                              getattr(subprocess, "CREATE_NO_WINDOW", 0)
        try:
            si = subprocess.STARTUPINFO()
            si.dwFlags |= subprocess.STARTF_USESHOWWINDOW    # SW_HIDE
            si.wShowWindow = 0
            kw["startupinfo"] = si
        except Exception:
            pass
    return kw


def _upd_stage2(record_file):
    """Wrapper: any crash in the background updater is logged, never lost."""
    try:
        return _upd_stage2_inner(record_file)
    except Exception:
        import traceback
        _upd_log("stage2 crashed: " + traceback.format_exc().replace("\n", " | "))


def _upd_stage2_inner(record_file):
    """Runs detached from %TEMP%. Reads update_path.txt (line 0: full path
    of the original program) and then: 1) deletes the old macro file,
    2) downloads the new solver from the repo, 3) renames it to the
    original name, 4) rewrites version.txt and starts the macro."""
    try:
        with open(record_file, "r", encoding="utf-8") as f:
            lines = f.read().splitlines()
        target = lines[0]                          # THE macro, not this temp copy
        install = lines[1] if len(lines) > 1 else os.path.dirname(target)
        new_version = lines[2].strip() if len(lines) > 2 else ""
        parent = int(lines[3]) if len(lines) > 3 and lines[3].strip().isdigit() else 0
    except (OSError, IndexError, ValueError):
        _upd_log("stage2: bad record file %r" % record_file)
        return
    _upd_log("stage2: target=%s version=%s" % (target, new_version))
    deadline = time.time() + 30.0                  # wait for parent to exit
    while _upd_pid_alive(parent) and time.time() < deadline:
        time.sleep(0.4)
    staged = target + ".new"                       # download first ...
    try:
        data = urllib.request.urlopen(urllib.request.Request(
            UPDATE_PROGRAM_URL, headers={
                "User-Agent": "ForsakengenUpdate/1.0"}), timeout=30).read()
        with open(staged, "wb") as f:
            f.write(data)
        # ... then delete the old file and take its name, so a failed
        # download can never leave the user with nothing
        if os.path.exists(target):
            os.remove(target)
        os.replace(staged, target)
        if new_version:
            with open(os.path.join(install, UPDATE_VERSION_FILE), "w",
                      encoding="utf-8") as f:
                f.write(new_version)
    except Exception as exc:
        _upd_log("stage2: download/replace failed: %r" % exc)
        try:
            os.remove(staged)
        except OSError:
            pass
        return                                     # old file is still in place
    _upd_log("stage2: replaced %s, version.txt updated" % target)
    try:
        os.remove(record_file)                     # path file no longer needed
    except OSError:
        pass
    exe = shutil.which("pythonw") or shutil.which("python")
    if exe:
        try:
            subprocess.Popen([exe, target], cwd=install,
                             **_upd_silent_kwargs())   # 4) start it silently
        except Exception:
            pass
    try:                                           # clean up our temp copy
        own = os.path.abspath(__file__)
        if os.path.basename(own).startswith(UPDATE_TMP_NAME):
            os.remove(own)
    except OSError:
        pass


def _upd_apply(new_version):
    """User said yes: record path, spawn the temp copy, exit so the old
    file is unlocked."""
    app = _upd_app_path()
    record = os.path.join(tempfile.gettempdir(), UPDATE_PATH_FILE)
    with open(record, "w", encoding="utf-8") as f:
        f.write("\n".join([app, os.path.dirname(app), new_version,
                           str(os.getpid())]))
    _upd_log("apply: record=%s app=%s" % (record, app))
    if getattr(sys, "frozen", False):
        suffix = ".exe" if sys.platform == "win32" else ""
        temp_copy = os.path.join(tempfile.gettempdir(), UPDATE_TMP_NAME + suffix)
        shutil.copyfile(sys.executable, temp_copy)
        launcher = [temp_copy]
        args = ["--apply", str(os.getpid()), record]
    else:
        temp_copy = os.path.join(tempfile.gettempdir(), UPDATE_TMP_NAME + ".py")
        shutil.copyfile(os.path.abspath(__file__), temp_copy)
        launcher = [sys.executable, temp_copy]
        args = ["--apply", str(os.getpid()), record]
    subprocess.Popen(launcher + args, cwd=tempfile.gettempdir(),
                     **_upd_silent_kwargs())
    time.sleep(0.8)          # give the copy time to read the record
    os._exit(0)


def _upd_check_in_bg(root):
    """Worker thread: strict compare, then ask on the GUI thread."""
    local = _upd_ensure_local()
    try:
        remote = _upd_fetch_text(UPDATE_VERSION_URL)
    except Exception:
        return                      # offline: silently skip this start
    if local is not None and remote == local:
        return
    def ask():
        if messagebox.askyesno(
                "Forsakengen Update",
                "New version detected. Do you want to update it?\n\n"
                "Update %s is available. (installed: %s)" %
                (remote, local or "unknown")):
            _upd_apply(remote)
    try:
        root.after(0, ask)
    except Exception:
        pass


if __name__ == "__main__":
    if "--apply" in sys.argv:
        _i = sys.argv.index("--apply")
        # argv = [--apply, PARENT_PID, RECORD_PATH] -> the record is at +2
        _upd_stage2(sys.argv[_i + 2] if len(sys.argv) > _i + 2 else "")
        sys.exit(0)
    app = BotApp()
    threading.Thread(target=_upd_check_in_bg, args=(app,), daemon=True).start()
    app.mainloop()

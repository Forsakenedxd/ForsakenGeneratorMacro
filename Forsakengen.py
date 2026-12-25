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

# --- OFFICIAL PALETTE ---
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
GAME_PALETTE_BGR = np.array([(b, g, r) for (r, g, b) in GAME_PALETTE_RGB], dtype=float)
PALETTE_SNAP_MAX = 60.0

def _snap_to_palette(bgr):
    v = np.asarray(bgr, float)
    d = np.sqrt(np.sum((GAME_PALETTE_BGR - v) ** 2, axis=1))
    i = int(np.argmin(d))
    if float(d[i]) <= PALETTE_SNAP_MAX:
        return GAME_PALETTE_BGR[i]
    return v

sct = mss.MSS()

def take_screenshot(x, y, w, h):
    monitor = {"top": y, "left": x, "width": w, "height": h}
    sct_img = sct.grab(monitor)
    return np.array(sct_img)[:, :, :3]

DRAG_STEP = 6
DRAG_STEP_DELAY = 0.003
DRAG_SETTLE = 0.025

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
        if abort_check and abort_check():
            return
        pydirectinput.moveRel(int(step_x), int(step_y))
        time.sleep(DRAG_STEP_DELAY)
    if abort_check and abort_check():
        return
    win32api.SetCursorPos((target_x, target_y))

class FlowSolver:
    @staticmethod
    def solve(grid, time_limit=5.0):
        rows = len(grid)
        cols = len(grid[0]) if rows else 0
        n = rows * cols
        if n == 0: return None

        endpoints = {}
        for r in range(rows):
            for c in range(cols):
                v = int(grid[r][c])
                if v != 0: endpoints.setdefault(v, []).append((r, c))
        if not endpoints: return None
        for color, pts in endpoints.items():
            if len(pts) != 2: return None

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
            used[s] = True
        deg = [sum(1 for x in adj[i] if not used[x]) for i in range(n)]
        used_count = sum(used)
        path_cells = {p: [] for p in pids}
        solution = {}

        def reachable(a, b, blocked):
            seen = {a}
            dq = deque([a])
            while dq:
                cur = dq.popleft()
                if cur == b: return True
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
            if used_count + need > n: return False
            seen = [False] * n
            for i in range(n):
                if used[i] or seen[i]: continue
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
                            if nxt in blocked: has_ep = True
                if not has_ep: return False
            return True

        def degree_scan(open_list, heads):
            open_set = set(open_list)
            head_cells = [heads[q] for q in open_list]
            for x in range(n):
                if used[x]: continue
                d = deg[x]
                owner = endpoint_owner.get(x)
                if d == 0:
                    if owner is None or owner not in open_set: return False
                    if x == start_of[owner] and heads[owner] == x:
                        if target_of[owner] not in adj[x]: return False
                    elif heads[owner] not in adj[x]: return False
                elif d == 1 and owner is None:
                    if not any(h in adj[x] for h in head_cells): return False
            return True

        def candidates(q, head):
            return [c for c in adj[head] if not used[c] and (c not in endpoint_owner or endpoint_owner[c] == q)]

        def dfs(open_list, heads):
            nonlocal used_count
            check_time()
            if not open_list:
                if used_count != n: return False
                for p in pids: solution[p] = [start_of[p]] + path_cells[p]
                return True
            best_p, best_cands = None, None
            for q in open_list:
                cands = candidates(q, heads[q])
                if not cands: return False
                if best_cands is None or len(cands) < len(best_cands):
                    best_p, best_cands = q, cands
                    if len(cands) == 1: break
            t = target_of[best_p]
            open_set_own = set(open_list)
            best_cands.sort(key=lambda c: abs(c // cols - t // cols) + abs(c % cols - t % cols))
            head0 = heads[best_p]
            for c in best_cands:
                used[c] = True
                used_count += 1
                for x in adj[c]:
                    if not used[x]: deg[x] -= 1
                path_cells[best_p].append(c)
                if c == t:
                    open2 = [q for q in open_list if q != best_p]
                    if not open2:
                        if used_count == n:
                            for p in pids: solution[p] = [start_of[p]] + path_cells[p]
                            return True
                    else:
                        if completion_feasible(open2, heads) and degree_scan(open2, heads) and dfs(open2, heads):
                            return True
                else:
                    dead = False
                    for x in adj[c]:
                        if used[x] or deg[x] != 0 or x == t: continue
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
                        if dfs(open_list, heads): return True
                        heads[best_p] = head0
                path_cells[best_p].pop()
                for x in adj[c]:
                    if not used[x]: deg[x] += 1
                used[c] = False
                used_count -= 1
            return False

        heads = dict(start_of)
        open_all = list(pids)
        try:
            if completion_feasible(open_all, heads) and degree_scan(open_all, heads) and dfs(open_all, heads):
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

def _find_board(img):
    out = []
    hsv = cv2.cvtColor(img, cv2.COLOR_BGR2HSV)
    dark = cv2.inRange(hsv, np.array([0, 0, 0]), np.array([180, 255, 60]))
    cnts, _ = cv2.findContours(dark, cv2.RETR_EXTERNAL, cv2.CHAIN_APPROX_SIMPLE)
    cands = []
    for cnt in cnts:
        bx, by, bw, bh = cv2.boundingRect(cnt)
        if bw < 150 or bh < 150: continue
        if 0.85 < float(bw) / bh < 1.15: cands.append((bw * bh, (bx, by, bw, bh)))
    if cands:
        cands.sort(reverse=True)
        out.append((cands[0][1], "dark"))
    whiteish = cv2.inRange(hsv, np.array([0, 0, 170]), np.array([180, 70, 255]))
    whiteish = cv2.morphologyEx(whiteish, cv2.MORPH_CLOSE, np.ones((15, 15), np.uint8))
    cnts, _ = cv2.findContours(whiteish, cv2.RETR_EXTERNAL, cv2.CHAIN_APPROX_SIMPLE)
    best, best_a = None, 0
    for cnt in cnts:
        bx, by, bw, bh = cv2.boundingRect(cnt)
        if bw < 150 or bh < 150: continue
        if 0.8 < float(bw) / bh < 1.2 and bw * bh > best_a:
            best_a, best = bw * bh, (bx, by, bw, bh)
    if best:
        bx, by, bw, bh = best
        mx, my = int(bw * 0.02), int(bh * 0.02)
        out.append(((bx + mx, by + my, bw - mx * 2, bh - my * 2), "border"))
    return out

def _colors_match(bgr_a, bgr_b):
    a = np.asarray(bgr_a, float)
    b = np.asarray(bgr_b, float)
    if float(np.sqrt(np.sum((a - b) ** 2))) >= 50: return False
    ca = a / max(float(np.sum(a)), 1.0)
    cb = b / max(float(np.sum(b)), 1.0)
    return float(np.sqrt(np.sum((ca - cb) ** 2))) < 0.11

def _find_dots(board_img):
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
            if area < max(150.0, board_area * 0.0004) or area > board_area * 0.06: continue
            bx, by, bw2, bh2 = cv2.boundingRect(cnt)
            if bh2 == 0 or not (0.5 < float(bw2) / bh2 < 2.0): continue
            perim = cv2.arcLength(cnt, True)
            circ = (4 * math.pi * area / (perim * perim)) if perim > 0 else 0.0
            if circ < 0.45: continue
            out.append((cnt, area, (bx, by, bw2, bh2)))
        return out

    def keep_dot_scale(pl):
        if len(pl) < 4: return pl
        med = float(np.median([t[2] for t in pl]))
        return [t for t in pl if 0.15 * med <= t[2] <= 4.0 * med]

    def median_color(cnt, area):
        blob = np.zeros((bh_, bw_), np.uint8)
        cv2.drawContours(blob, [cnt], -1, 255, -1)
        core = cv2.bitwise_and(blob, cv2.bitwise_not(mask_text))
        if np.count_nonzero(core) < area * 0.2: core = blob
        core = cv2.erode(core, np.ones((5, 5), np.uint8))
        px = board_img[core > 0]
        if px.size == 0: px = board_img[blob > 0]
        return np.median(px, axis=0)

    def overlaps(rect, rects):
        ax, ay, aw, ah = rect
        for bx, by, bw2, bh2 in rects:
            if ax < bx + bw2 and bx < ax + aw and ay < by + bh2 and by < ay + ah:
                return True
        return False

    def moments_cxcy(cnt):
        M = cv2.moments(cnt)
        if M["m00"] == 0: return None
        return (M["m10"] / M["m00"], M["m01"] / M["m00"])

    def region_color(bm, cx, cy, rad):
        # Median blob colour in a disc around (cx, cy), digits excluded.
        x0, x1 = max(0, int(cx - rad)), min(bw_, int(cx + rad) + 1)
        y0, y1 = max(0, int(cy - rad)), min(bh_, int(cy + rad) + 1)
        if x1 <= x0 or y1 <= y0: return None
        yy, xx = np.ogrid[y0:y1, x0:x1]
        disc = ((yy - cy) ** 2 + (xx - cx) ** 2) <= rad * rad
        core = disc & (bm[y0:y1, x0:x1] > 0) & (mask_text[y0:y1, x0:x1] == 0)
        if np.count_nonzero(core) < 30:
            core = disc & (bm[y0:y1, x0:x1] > 0)
        px = board_img[y0:y1, x0:x1][core]
        if px.size == 0: return None
        return np.median(px, axis=0)

    def blob_mask(cnt):
        m = np.zeros((bh_, bw_), np.uint8)
        cv2.drawContours(m, [cnt], -1, 255, -1)
        return m

    def split_big_blob(cnt, area, rect):
        """A highlight capsule from the game can merge several dots plus the
        path fill between them into one big blob. The white digits still mark
        each dot's centre, so use digit clusters inside the blob to split it."""
        bm = blob_mask(cnt)
        # No opening here: white digits on dark dots (violet, deep blue) have
        # thin anti-aliased strokes that a 3x3 open erases, leaving fragments
        # too small for the old area filter - the capsule then never splits
        # and both dots of the pair are lost.
        txt = cv2.bitwise_and(mask_text, bm)
        tc, _ = cv2.findContours(txt, cv2.RETR_EXTERNAL, cv2.CHAIN_APPROX_SIMPLE)
        cents = []
        for c in tc:
            if cv2.contourArea(c) < 4: continue
            cc = moments_cxcy(c)
            if cc: cents.append(cc)
        groups = []
        for cx, cy in cents:          # merge digit fragments of one number
            for g in groups:
                if abs(cx - g[0]) < 24 and abs(cy - g[1]) < 24:
                    g[0] = (g[0] + cx) / 2; g[1] = (g[1] + cy) / 2
                    break
            else:
                groups.append([cx, cy])
        if len(groups) < 2: return []
        rad = max(8.0, 0.35 * min(rect[2], rect[3]))
        pieces = []
        for cx, cy in groups:
            col = region_color(bm, cx, cy, rad)
            if col is None: continue
            r = int(rad)
            pieces.append((cx, cy, max(1, area // len(groups)),
                           (int(cx - r), int(cy - r), 2 * r, 2 * r), col))
        return pieces if len(pieces) >= 2 else []

    # Thin bridges (grid lines, faint capsule edges) can merge the two dots of
    # a pair - or a whole board region - into one elongated blob that the
    # aspect filter in round_blobs rejects, silently dropping both dots. A
    # wider opening severs those bridges while the dots (solid discs) survive;
    # these candidates are deduped against the plain-mask ones via `taken`.
    def has_digit(rect):
        """Real dots carry a white number at their centre; severed path or
        grid-line fragments do not. Used to vet candidates from the extra
        (bridge-severed) passes so they cannot add phantom dots."""
        bx, by, bw2, bh2 = rect
        sub = mask_text[max(0, by):by + bh2, max(0, bx):bx + bw2]
        return bool(np.count_nonzero(sub) >= 10)

    def split_only_blobs(mask):
        """Merged-dot blobs that FAIL the aspect filter: two dots of a pair
        bridged by a highlight capsule or grid line form a ~1:2 (or 2:1)
        shape. Never kept whole - only a successful digit split accepts them."""
        m = cv2.morphologyEx(mask, cv2.MORPH_OPEN, kernel)
        cnts, _ = cv2.findContours(m, cv2.RETR_EXTERNAL, cv2.CHAIN_APPROX_SIMPLE)
        out = []
        for cnt in cnts:
            area = cv2.contourArea(cnt)
            if area < max(150.0, board_area * 0.0008) or area > board_area * 0.06: continue
            bx, by, bw2, bh2 = cv2.boundingRect(cnt)
            if bh2 == 0 or not (0.28 < float(bw2) / bh2 < 3.6): continue
            perim = cv2.arcLength(cnt, True)
            circ = (4 * math.pi * area / (perim * perim)) if perim > 0 else 0.0
            if circ < 0.30: continue
            out.append((cnt, area, (bx, by, bw2, bh2)))
        return out

    mask_open = cv2.morphologyEx(mask_dot, cv2.MORPH_OPEN, np.ones((9, 9), np.uint8))
    cand1 = round_blobs(cv2.bitwise_and(mask_dot, cv2.bitwise_not(mask_text)))
    cand2 = round_blobs(mask_dot)
    cand3 = [t for t in round_blobs(cv2.bitwise_and(mask_open, cv2.bitwise_not(mask_text))) if has_digit(t[2])]
    cand4 = [t for t in round_blobs(mask_open) if has_digit(t[2])]
    cand5 = split_only_blobs(mask_dot)
    cand6 = split_only_blobs(mask_open)
    areas = sorted(a for _c, a, _r in cand1 + cand2 + cand3 + cand4)
    med = float(np.median(areas)) if areas else 0.0
    if med > 0:
        smaller = [a for a in areas if a <= 2.2 * med]
        if smaller: med = float(np.median(smaller))

    # Pipe-merged dots: when a pair is already piped, its dots merge with the
    # pipe (and the dark route tint the game paints over completed pairs) into
    # one huge blob that no round-blob pass accepts and whose area also
    # exceeds the split path's cap. Recover them in two steps: keep only the
    # bright route pixels (the tint's V sits ~73-90, the route >= 160), then
    # strip the pipes with an opening sized between the pipe width and the
    # dot diameter (pipe ~0.63 x dot here), which leaves each dot as an
    # isolated disc that the digit check vets.
    med_guess = med if med > 0 else max(800.0, board_area * 0.005)
    dot_d = 2.0 * math.sqrt(med_guess / math.pi)
    ksz = int(dot_d * 0.72)
    ksz += (ksz + 1) % 2
    ksz = max(11, min(61, ksz))
    bright = cv2.bitwise_and(mask_dot, cv2.inRange(hsv, np.array([0, 0, 130]), np.array([180, 255, 255])))
    strip = cv2.morphologyEx(
        bright, cv2.MORPH_OPEN, cv2.getStructuringElement(cv2.MORPH_ELLIPSE, (ksz, ksz)))
    cand7 = [t for t in round_blobs(strip) if has_digit(t[2])]

    dots = []
    taken = []
    for cnt, area, rect in cand1 + cand2 + cand3 + cand4:
        if overlaps(rect, taken): continue
        cc = moments_cxcy(cnt)
        if cc is None: continue
        if med > 0 and area > 2.2 * med:
            pieces = split_big_blob(cnt, area, rect)
            if pieces:
                dots.extend(pieces)
                taken.extend(p[3] for p in pieces)
                continue
        dots.append((cc[0], cc[1], area, rect, median_color(cnt, area)))
        taken.append(rect)
    for cnt, area, rect in cand5 + cand6:
        # Merged-pair blobs: rescue the two dots via their white digits only.
        if overlaps(rect, taken): continue
        pieces = split_big_blob(cnt, area, rect)
        if pieces:
            dots.extend(pieces)
            taken.extend(p[3] for p in pieces)
    for cnt, area, rect in cand7:
        # Dots dug out of their own pipes by the strip pass.
        if overlaps(rect, taken): continue
        cc = moments_cxcy(cnt)
        if cc is None: continue
        dots.append((cc[0], cc[1], area, rect, median_color(cnt, area)))
        taken.append(rect)
    dots = keep_dot_scale(dots)

    out = []
    for cx, cy, area, _rect, bgr in dots:
        if bgr is None or not np.all(np.isfinite(bgr)): continue
        out.append({"cx": cx, "cy": cy, "bgr": bgr, "area": area})
    return out

def _cluster_pairs(dots):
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
    n = len(vals)
    if n < 2 or k < 2: return None
    vals = sorted(vals)
    min_pitch = 20.0
    pitches = set()
    for i in range(n):
        for j in range(i + 1, n):
            d = vals[j] - vals[i]
            if d < min_pitch: continue
            for m in range(1, k):
                p = d / m
                if min_pitch <= p <= extent * 1.05:
                    pitches.add(round(p * 2.0) / 2.0)
    best = None
    for p in sorted(pitches):
        tol = max(6.0, 0.22 * p)
        target = (extent - k * p) / 2.0
        origins = set()
        for v in vals:
            for idx in range(k):
                o = v - (idx + 0.5) * p
                if o < -0.10 * extent or o + k * p > extent * 1.10: continue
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
            if inl >= max(3, n - 2) and (best is None or (inl, -asym, -sse) > (best[2], -best[4], -best[3])):
                best = (o, p, inl, sse, asym)
                if inl == n and asym < 2.0: return best
    return best

def _assign_grid(dots, k, w, h):
    cell_w, cell_h = w / k, h / k
    lim = 0.15 * max(cell_w, cell_h)
    cells, err, asym = {}, 0.0, 0.0
    ok = True
    for d in dots:
        col = int(d["cx"] / cell_w)
        row = int(d["cy"] / cell_h)
        if not (0 <= col < k and 0 <= row < k):
            ok = False; break
        if (row, col) in cells:
            ok = False; break
        e = math.hypot(d["cx"] - (col + 0.5) * cell_w, d["cy"] - (row + 0.5) * cell_h)
        if e > lim:
            ok = False; break
        cells[(row, col)] = d
        err += e

    # The even-division pass above can "succeed" while being visibly off
    # (board offset inside the detected bbox, true pitch != w/k). The axis
    # fit below finds origin+pitch freely and is far more accurate, so run
    # it even when the first pass worked and keep the better result.
    # Otherwise a fine over-split lattice (e.g. 9x9 half-pitch over a 6x6
    # board) fits the dots better than the true grid and wins in _choose_grid.
    candidates = []
    if ok:
        candidates.append((0, err, cells, 0.0, (0.0, 0.0, cell_w, cell_h)))
    fx = _fit_axis([d["cx"] for d in dots], k, w)
    fy = _fit_axis([d["cy"] for d in dots], k, h)
    if fx is not None and fy is not None:
        ox, px = fx[0], fx[1]
        oy, py = fy[0], fy[1]
        lim2 = max(6.0, 0.30 * min(px, py))
        scored = []
        for d in dots:
            col = int(round((d["cx"] - ox) / px - 0.5))
            row = int(round((d["cy"] - oy) / py - 0.5))
            if not (0 <= col < k and 0 <= row < k): continue
            e = math.hypot(d["cx"] - (ox + (col + 0.5) * px), d["cy"] - (oy + (row + 0.5) * py))
            if e <= lim2: scored.append((e, row, col, d))
        scored.sort(key=lambda t: t[0])
        if len(scored) >= max(4, len(dots) - 2):
            cells2, err2 = {}, 0.0
            for e, row, col, d in scored:
                if (row, col) in cells2: continue
                cells2[(row, col)] = d
                err2 += e
            if len(cells2) >= max(4, len(dots) - 2):
                asym2 = fx[4] + fy[4]
                candidates.append((len(dots) - len(cells2), err2, cells2, asym2, (ox, oy, px, py)))
    if not candidates: return None
    _drops, err, cells, asym, fit = min(candidates, key=lambda t: (t[0], t[1]))

    cols = sorted({c for (_r, c) in cells})
    rows = sorted({r for (r, _c) in cells})
    margin = cols[0] + (k - 1 - cols[-1]) + rows[0] + (k - 1 - rows[-1])
    grid = [[0] * k for _ in range(k)]
    for (row, col), d in cells.items(): grid[row][col] = d["pair"]
    return grid, cells, err, margin, asym, fit

def _choose_grid(dots, w, h, grid_size):
    order = []
    gs = int(grid_size) if grid_size else None
    if gs and gs >= 2 and w >= gs and h >= gs: order.append(gs)
    for k in range(4, 10):
        if k not in order and w >= k and h >= k: order.append(k)
    best = None
    for k in order:
        res = _assign_grid(dots, k, w, h)
        if res is None: continue
        drops = len(dots) - len(res[1])
        # The saved grid size is authoritative for a saved scheme: when it
        # fits with no dropped dots, keep it even if another lattice edges
        # it out on raw fit error (an over-split half-pitch grid - e.g. 9x9
        # over a 6x6 board - always fits dots "better"). Auto-correct to a
        # different size only when the saved size actually drops dots.
        key = (drops, 0 if k == gs else 1, res[2], res[4], res[3])
        if best is None or key < best[0]: best = (key, (k, res[0], res[1], res[5]))
    return best[1] if best else None

def detect_board(img, grid_size):
    ih, iw = img.shape[:2]
    mx, my = int(iw * 0.03), int(ih * 0.03)
    candidates = _find_board(img)
    candidates.append(((mx, my, iw - mx * 2, ih - my * 2), "margins"))

    debug_img = img.copy()
    best_fail = None
    for (x_off, y_off, w, h), source in candidates:
        info = {"dots": 0, "board": source, "grid": None, "auto": False}
        geom = {"x": x_off, "y": y_off, "w": w, "h": h, "info": info}
        if w < 120 or h < 120: continue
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
            if best_fail is None or best_fail[0] < 0: best_fail = (0, geom, source)
            continue

        _cluster_pairs(dots)
        chosen = _choose_grid(dots, w, h, grid_size)
        if chosen is None:
            if best_fail is None or best_fail[0] < len(dots): best_fail = (len(dots), geom, source)
            continue

        k, grid, cells, fit = chosen
        info["grid"] = k
        info["auto"] = bool(grid_size) and k != int(grid_size)
        ox_f, oy_f, cell_w, cell_h = fit
        geom.update({"ox": ox_f, "oy": oy_f, "cell_w": cell_w, "cell_h": cell_h})
        dot_coords = {}
        for (row, col), d in cells.items(): dot_coords[(row, col)] = (int(x_off + d["cx"]), int(y_off + d["cy"]))
        for i in range(1, k):
            cv2.line(debug_img, (x_off + int(ox_f + i * cell_w), y_off), (x_off + int(ox_f + i * cell_w), y_off + h), (0, 0, 255), 2)
            cv2.line(debug_img, (x_off, y_off + int(oy_f + i * cell_h)), (x_off + w, y_off + int(oy_f + i * cell_h)), (0, 0, 255), 2)
        return grid, dot_coords, debug_img, geom

    if best_fail is not None: return None, None, debug_img, best_fail[1]
    return None, None, debug_img, {"x": 0, "y": 0, "w": iw, "h": ih, "info": {"dots": 0, "board": "none", "grid": None, "auto": False}}

def cell_center(geom, r, c):
    return (int(geom["x"] + geom.get("ox", 0.0) + (c + 0.5) * geom["cell_w"]),
            int(geom["y"] + geom.get("oy", 0.0) + (r + 0.5) * geom["cell_h"]))

def draw_solution(debug_img, solution, dot_coords, geom):
    out = debug_img.copy()
    palette = [(0, 255, 255), (255, 0, 255), (0, 255, 0), (255, 255, 0), (0, 128, 255), (255, 0, 0), (0, 255, 128), (128, 0, 255)]
    for pair_id, path in solution.items():
        pts = [dot_coords[cell] if cell in dot_coords else cell_center(geom, *cell) for cell in path]
        cv2.polylines(out, [np.array(pts, np.int32)], False, palette[(pair_id - 1) % len(palette)], 3)
    return out

def route_dirs(path):
    step = {(0, 1): "R", (0, -1): "L", (1, 0): "D", (-1, 0): "U"}
    return " ".join(step[(r2 - r1, c2 - c1)] for (r1, c1), (r2, c2) in zip(path, path[1:]))

# --- MISSING-PAIR FIX PASS (added) -------------------------------------------
# The full-coverage solver needs a blank board. When a puzzle is already
# half-piped (or a drag failed halfway), this pass reads the pipes that are
# on the board, keeps them, and only connects the pairs that are still
# stranded - through the empty cells, plus the pair's own leftover segments
# (the game resets those when you re-drag from its dot). plan_draw() decides
# which mode to use, and _run_solve re-checks the board after drawing so a
# drag that did not register gets redrawn instead of being lost.

def _patch_pipe_color(img, cx, cy, rad):
    """Color of whatever is painted in this cell, or None when the cell is the
    plain dark board. Uses the brighter pixels of the center patch, so a pipe
    bend that only covers part of the cell still reads as its color while the
    dark board texture never does."""
    patch = img[max(0, cy - rad):cy + rad, max(0, cx - rad):cx + rad]
    if not patch.size:
        return None
    flat = patch.reshape(-1, 3).astype(float)
    bright = flat[flat.max(axis=1) >= 40]
    if bright.shape[0] < max(12, int(0.04 * flat.shape[0])):
        return None
    return np.median(bright, axis=0)


def _match_pipe_pair(sample, refs):
    """Best pair id for a cell color among (pair_id, color) references, or 0.
    Chromaticity is brightness-independent, so a shaded pipe still matches its
    dot; hard Euclidean + brightness gates keep dark board noise from
    matching anything."""
    best = None
    for pid, ref in refs:
        eu = float(np.sqrt(np.sum((sample - ref) ** 2)))
        if eu >= 150:
            continue
        cs = sample / max(float(np.sum(sample)), 1.0)
        cr = ref / max(float(np.sum(ref)), 1.0)
        cd = float(np.sqrt(np.sum((cs - cr) ** 2)))
        if cd >= 0.11:
            continue
        key = (round(cd, 4), round(eu, 1))
        if best is None or key < best[0]:
            best = (key, pid)
    return best[1] if best else 0


def read_pipe_grid(img, geom, raw_grid):
    """Classify every cell: 0 = empty, pair_id = that pair's pipe or dot.
    Returns (pipes, endpoints) with endpoints[pair_id] = [(row, col), ...]."""
    k = len(raw_grid)
    rad = max(4, int(0.18 * min(geom.get("cell_w", 1), geom.get("cell_h", 1))))
    pipes = [[0] * k for _ in range(k)]
    endpoints = {}
    pair_colors = {}
    for r in range(k):
        for c in range(k):
            pid = int(raw_grid[r][c])
            if pid:
                pipes[r][c] = pid
                endpoints.setdefault(pid, []).append((r, c))
                cx, cy = cell_center(geom, r, c)
                patch = img[max(0, cy - rad):cy + rad, max(0, cx - rad):cx + rad]
                if patch.size:
                    pair_colors.setdefault(pid, []).append(np.median(patch.reshape(-1, 3), axis=0))

    def refs():
        return [(pid, col) for pid in sorted(pair_colors) for col in pair_colors[pid]]

    # Pass 1: match every unpainted cell against the dot colors. Cells that
    # pass but lose the best-match vote stay candidates for pass 2.
    sampled = []
    for r in range(k):
        for c in range(k):
            if pipes[r][c]:
                continue
            cx, cy = cell_center(geom, r, c)
            sample = _patch_pipe_color(img, cx, cy, rad)
            if sample is None:
                continue
            sampled.append(((r, c), sample))
            pid = _match_pipe_pair(sample, refs())
            if pid:
                pipes[r][c] = pid
    # Pass 2: region growing - cells painted in pass 1 become extra color
    # references for their pair, which also catches pipes rendered in a
    # different shade than their dots.
    for pid in sorted(pair_colors):
        cols = [s for (rc, s) in sampled if pipes[rc[0]][rc[1]] == pid]
        if cols:
            pair_colors[pid].append(np.median(np.array(cols), axis=0))
    for (r, c), sample in sampled:
        if pipes[r][c]:
            continue
        pid = _match_pipe_pair(sample, refs())
        if pid:
            pipes[r][c] = pid
    return pipes, endpoints


def _fix_bfs(a, b, blocked, k):
    """Shortest path a->b through cells not in blocked (a and b always pass)."""
    if a == b:
        return [a]
    prev = {a: None}
    dq = deque([a])
    while dq:
        cur = dq.popleft()
        r, c = cur
        for dr, dc in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            nxt = (r + dr, c + dc)
            if not (0 <= nxt[0] < k and 0 <= nxt[1] < k) or nxt in prev or nxt in blocked:
                continue
            prev[nxt] = cur
            if nxt == b:
                path = [nxt]
                while prev[path[-1]] is not None:
                    path.append(prev[path[-1]])
                return path[::-1]
            dq.append(nxt)
    return None


def _fix_candidates(a, b, blocked_set, allowed, k, max_paths=24, node_budget=40000):
    """Candidate paths a->b, shortest first: the plain BFS shortest path
    (identical to the old behaviour) plus longer alternatives found by a
    bounded DFS, so the connector can backtrack when the shortest path would
    wall in a later pair. blocked_set = cells that may not be entered;
    allowed = cells that may be used as intermediate steps (b always ends)."""
    cands = [p for p in (_fix_bfs(a, b, blocked_set, k),) if p]
    if not cands:
        return []
    seen = {tuple(p) for p in cands}
    paths = []
    budget = [node_budget]

    def dfs(cur, path, slack):
        if budget[0] <= 0 or len(paths) >= max_paths:
            return
        budget[0] -= 1
        if cur == b:
            if tuple(path) not in seen:
                seen.add(tuple(path))
                paths.append(path[:])
            return
        r, c = cur
        if len(path) - 1 + abs(r - b[0]) + abs(c - b[1]) > l0 + slack:
            return
        for dr, dc in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            nxt = (r + dr, c + dc)
            if (0 <= nxt[0] < k and 0 <= nxt[1] < k and nxt not in on_path
                    and (nxt == b or nxt in allowed)):
                on_path.add(nxt)
                path.append(nxt)
                dfs(nxt, path, slack)
                path.pop()
                on_path.discard(nxt)
                if len(paths) >= max_paths or budget[0] <= 0:
                    return

    l0 = len(cands[0]) - 1 if cands else 0
    for slack in (0, 2, 4, 6, 9, 12, 16, 25):
        if len(paths) >= max_paths or budget[0] <= 0:
            break
        on_path = {a}
        dfs(a, [a], slack)
    paths.sort(key=len)
    cands.extend(paths)
    return cands


def connect_missing_pairs(pipes, endpoints):
    """Paths for pairs whose dots are not linked yet: routes through empty
    cells plus the pair's own leftover pipe cells, keeping every other pair
    intact. Tries alternative routes and backtracks when one pair's shortest
    path would wall in another. Returns {pair_id: [(row, col), ...]} (empty =
    nothing missing / nothing connectable) or None when a pair does not have
    exactly two dots."""
    k = len(pipes)
    all_cells = {(r, c) for r in range(k) for c in range(k)}
    pair_cells = {}
    for r in range(k):
        for c in range(k):
            if pipes[r][c]:
                pair_cells.setdefault(pipes[r][c], set()).add((r, c))
    missing = []
    for pid, pts in endpoints.items():
        if len(pts) != 2:
            return None
        own = pair_cells.get(pid, set())
        if _fix_bfs(pts[0], pts[1], all_cells - own, k) is None:
            missing.append(pid)
    missing.sort(key=lambda p: (abs(endpoints[p][0][0] - endpoints[p][1][0])
                                + abs(endpoints[p][0][1] - endpoints[p][1][1])))
    blocked_base = {(r, c) for r in range(k) for c in range(k) if pipes[r][c]}
    results = {}
    steps = [2000]

    def solve(i, blocked):
        if i == len(missing):
            return True
        if steps[0] <= 0:
            return False
        steps[0] -= 1
        pid = missing[i]
        a, b = endpoints[pid]
        own = pair_cells.get(pid, set())
        free = (all_cells - blocked) | own
        for path in _fix_candidates(a, b, (blocked - own) - {a, b}, free, k):
            results[pid] = path
            if solve(i + 1, blocked | set(path)):
                return True
            del results[pid]
        return False

    if solve(0, blocked_base):
        return results
    # Could not satisfy every stranded pair jointly - keep whatever links
    # still fit (skipping dead ends) so the bot draws something useful.
    for pid in missing:
        a, b = endpoints[pid]
        own = pair_cells.get(pid, set())
        path = _fix_bfs(a, b, (blocked_base - own) - {a, b}, k)
        if path is None:
            continue
        results[pid] = path
        blocked_base |= set(path)
    return results


def existing_pipe_cells(pipes, endpoints):
    """Pipe cells on the board that are not dot cells (0 = fresh board)."""
    return sum(1 for row in pipes for v in row if v) - sum(len(v) for v in endpoints.values())


def plan_draw(pipes, endpoints, full_solution):
    """Decide what to draw for the board as read off the screen.

    Returns (mode, solution):
      "done" - every pair is already linked, draw nothing;
      "fix"  - board already has pipes: keep them and draw only the stranded
               pairs that can still be linked through the empty cells;
      "full" - draw the fresh full solution (fresh board, or the stranded
               pairs are walled in and a full redraw is the only way out);
      "none" - nothing drawable."""
    if existing_pipe_cells(pipes, endpoints) <= 0:
        if full_solution:
            return ("full", full_solution)
        fix = connect_missing_pairs(pipes, endpoints)
        if fix:
            return ("fix", fix)
        return ("none", None)
    fix = connect_missing_pairs(pipes, endpoints)
    if fix is None:
        if full_solution:
            return ("full", full_solution)
        return ("none", None)
    if not fix:
        return ("done", {})
    # Would every stranded pair actually be linked by these routes? If some
    # pair stays walled in, a full redraw is the only way out.
    k = len(pipes)
    all_cells = {(r, c) for r in range(k) for c in range(k)}
    pipes2 = [row[:] for row in pipes]
    for pid, path in fix.items():
        for (r, c) in path:
            pipes2[r][c] = pid
    for pid, pts in endpoints.items():
        own = {(r, c) for r in range(k) for c in range(k) if pipes2[r][c] == pid}
        if _fix_bfs(pts[0], pts[1], all_cells - own, k) is None:
            if full_solution:
                return ("full", full_solution)
            break
    return ("fix", fix)

# --- ROBLOX ASSET DOWNLOADER (added) -----------------------------------------
# Downloads any Roblox asset by ID or link into Forsakengen_Downloads/.
# Strategy, in order: direct delivery (public assets) -> the game-client batch
# route with YOUR own places as context (restricted audio/animations; needs
# robloxtoken.txt next to this file, buys nothing) -> the marketplace trick
# (free items get bought with your own token, R$0 only, never spends Robux)
# -> Roblox's official thumbnail render for image-type assets.

import re
import json
import urllib.error

_RBLX_DIR = os.path.dirname(os.path.abspath(__file__))
RBLX_TOKEN_FILE = os.path.join(_RBLX_DIR, "robloxtoken.txt")
RBLX_TOKEN_FILE2 = os.path.join(_RBLX_DIR, ".roblosecurity")
RBLX_DOWNLOAD_DIR = os.path.join(_RBLX_DIR, "Forsakengen_Downloads")
RBLX_MAX_SIZE = 1 * 1024 * 1024 * 1024
RBLX_BATCH_ROUTE = "https://assetdelivery.roblox.com/v2/assets/batch"
RBLX_BATCH_FALLBACK_PLACE = "1818"  # Roblox-owned public place, last-resort context
RBLX_BATCH_TYPE_NAMES = {
    1: "Image", 2: "TShirt", 3: "Audio", 4: "Mesh", 5: "Lua", 8: "Font",
    9: "Place", 10: "Model", 11: "Shirt", 12: "Pants", 13: "Decal",
    21: "Badge", 24: "Animation", 34: "GamePass", 40: "MeshPart",
    62: "Video", 64: "Bundle",
}
RBLX_ASSET_TYPE_NAMES = {
    1: "Image", 2: "T-Shirt", 3: "Audio", 4: "Mesh", 5: "Script", 8: "Font",
    9: "Place", 10: "Model", 11: "Shirt", 12: "Pants", 13: "Decal",
    21: "Badge", 24: "Animation", 34: "Game Pass", 40: "MeshPart",
    62: "Video", 64: "Bundle",
}
RBLX_ERROR_HINTS = {
    5: "Asset does not exist (wrong ID or deleted).",
    10: "Asset is not available (moderated, private or not publicly distributed).",
    11: "Roblox requires authentication for this asset.",
}
RBLX_IMAGE_TYPE_IDS = {1, 2, 11, 12, 13}


def rblx_parse_asset_id(text):
    """Asset ID from a bare number, a roblox.com link, or rbxassetid://."""
    text = str(text).strip()
    if text.isdigit():
        return text
    match = (re.search(r"rbxassetid://(\d+)", text, re.IGNORECASE)
             or re.search(r"(?:library|catalog|game-pass|badge|bundle|asset)/(\d+)", text)
             or re.search(r"[?&]id=(\d+)", text))
    if match:
        return match.group(1)
    match = re.search(r"\b(\d{6,})\b", text)
    return match.group(1) if match else None


def rblx_safe_name(name):
    clean = re.sub(r'[\\/*?:"<>|]', "", name).strip()
    return clean if clean else "Unknown"


def rblx_read_token_file(path):
    """First non-empty, non-comment line of a token file, or None. Never logged."""
    try:
        with open(path, "r", encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if line and not line.startswith("#"):
                    return line
    except OSError:
        pass
    return None


def rblx_http(url, headers=None, data=None, method="GET", timeout=25):
    """One HTTP request. Returns (status, headers_dict, body_bytes); status 0
    means a connection-level failure. HTTP error bodies are returned too."""
    req = urllib.request.Request(url, headers=headers or {}, data=data, method=method)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return resp.status, dict(resp.headers), resp.read()
    except urllib.error.HTTPError as e:
        body = b""
        try:
            body = e.read()
        except Exception:
            pass
        return e.code, dict(e.headers or {}), body
    except (urllib.error.URLError, OSError, TimeoutError) as e:
        return 0, {}, str(e).encode("utf-8", "replace")


def rblx_stream(url, headers, filepath):
    """GET + chunked stream to file (redirects followed). Returns a dict with
    ok, head (first bytes), error, ctype, status and body (for error JSONs)."""
    out = {"ok": False, "head": None, "error": None, "ctype": "", "status": 0, "body": b""}
    try:
        req = urllib.request.Request(url, headers=headers or {})
        with urllib.request.urlopen(req, timeout=60) as resp:
            out["status"] = resp.status
            out["ctype"] = resp.headers.get("Content-Type", "")
            head = b""
            total = 0
            with open(filepath, "wb") as f:
                while True:
                    chunk = resp.read(1024 * 1024)
                    if not chunk:
                        break
                    if len(head) < 64:
                        head += chunk[:64 - len(head)]
                    total += len(chunk)
                    if total > RBLX_MAX_SIZE:
                        out["error"] = f"Asset is over {RBLX_MAX_SIZE // (1024 * 1024)} GB. Refusing."
                        return out
                    f.write(chunk)
            if total == 0:
                out["error"] = "Roblox returned an empty file."
                return out
            out["ok"] = True
            out["head"] = head
            return out
    except urllib.error.HTTPError as e:
        out["status"] = e.code
        try:
            out["body"] = e.read()
        except Exception:
            pass
        out["error"] = f"HTTP {e.code}"
        return out
    except (urllib.error.URLError, OSError, TimeoutError) as e:
        out["error"] = f"Connection error during download: {e}"
        return out


def rblx_sniff_ext(head, content_type, type_id):
    """File extension from magic bytes, then Content-Type, then asset type."""
    if head.startswith(b"\x89PNG"): return ".png"
    if head.startswith(b"\xff\xd8\xff"): return ".jpg"
    if head.startswith(b"GIF8"): return ".gif"
    if head.startswith(b"OggS"): return ".ogg"
    if head.startswith(b"ID3") or (len(head) > 2 and head[0] == 0xFF and head[1] & 0xE0 == 0xE0):
        return ".mp3"
    if head[:4] == b"RIFF": return ".wav" if head[8:12] == b"WAVE" else ".avi"
    if head[:4] == b"\x1aE\xdf\xa3": return ".webm"
    if len(head) > 12 and head[4:8] == b"ftyp": return ".mp4"
    if head.startswith(b"\x00\x01\x00\x00") or head.startswith(b"OTTO"): return ".ttf"
    if head.startswith(b"<roblox") or head.startswith(b"<?xml"):
        return ".rbxl" if type_id == 9 else ".rbxm"
    if len(head) > 4 and head[0] == 0x01 and head[2] == 0x02 and head[3] == 0x00:
        return ".mesh"
    ct = (content_type or "").split(";")[0].strip().lower()
    ct_map = {"image/png": ".png", "image/jpeg": ".jpg", "image/webp": ".webp",
              "image/bmp": ".bmp", "audio/ogg": ".ogg", "audio/mpeg": ".mp3",
              "audio/wav": ".wav", "audio/x-wav": ".wav", "audio/midi": ".mid",
              "audio/flac": ".flac", "video/mp4": ".mp4", "video/webm": ".webm",
              "text/xml": ".rbxm", "application/xml": ".rbxm"}
    ext = ct_map.get(ct)
    if ext:
        return ".rbxl" if ext == ".rbxm" and type_id == 9 else ext
    if ct == "text/plain": return ".lua" if type_id == 5 else ".txt"
    return ".rbxl" if type_id == 9 else (".rbxm" if type_id == 10 else ".bin")


def rblx_json(body):
    try:
        return json.loads(body.decode("utf-8", "replace"))
    except Exception:
        return {}


def rblx_asset_meta(asset_id, headers):
    """Best-effort marketplace info: name, type_id, exists, product_id, price,
    seller_id, is_public_domain."""
    meta = {"name": None, "type_id": None, "exists": None, "product_id": 0,
            "price": None, "seller_id": None, "is_public_domain": False}
    status, _hdrs, body = rblx_http(f"https://economy.roblox.com/v2/assets/{asset_id}/details",
                                    headers=headers)
    if status == 200:
        data = rblx_json(body)
        meta.update({
            "name": data.get("Name"),
            "type_id": data.get("AssetTypeId"),
            "exists": True,
            "product_id": data.get("ProductId") or 0,
            "price": data.get("Price"),
            "seller_id": (data.get("Creator") or {}).get("Id"),
            "is_public_domain": bool(data.get("IsPublicDomain")),
        })
    elif status in (400, 404):
        meta["exists"] = False
    return meta


def rblx_download_direct(asset_id, headers, type_id, name, work_dir):
    """One asset-delivery attempt. Returns (filepath, filename, error, status)."""
    temp_path = os.path.join(work_dir, f"rblx_asset_{asset_id}_{time.time_ns()}.part")
    r = rblx_stream(f"https://assetdelivery.roblox.com/v1/asset/?id={asset_id}",
                    headers, temp_path)
    if r["ok"]:
        ext = rblx_sniff_ext(r["head"], r["ctype"], type_id)
        filename = rblx_safe_name(name or f"roblox_asset_{asset_id}") + ext
        filepath = os.path.join(work_dir, filename)
        os.replace(temp_path, filepath)
        return filepath, filename, "", 200
    if os.path.exists(temp_path):
        try: os.remove(temp_path)
        except OSError: pass
    roblox_message = ""
    try:
        err = (rblx_json(r["body"]).get("errors") or [{}])[0]
        roblox_message = (RBLX_ERROR_HINTS.get(err.get("code")) or err.get("message") or "").strip()
    except (AttributeError, IndexError):
        pass
    return None, None, (roblox_message or r["error"] or "HTTP error"), r["status"]


def rblx_own_place_ids(headers):
    """Place ids the token owner can build in (their games' root places)."""
    status, _hdrs, body = rblx_http("https://users.roblox.com/v1/users/authenticated",
                                    headers=headers)
    if status != 200:
        return []
    user_id = rblx_json(body).get("id")
    if not user_id:
        return []
    for access_filter in ("All", "Public"):
        status, _hdrs, body = rblx_http(
            f"https://games.roblox.com/v2/users/{user_id}/games"
            f"?accessFilter={access_filter}&sortOrder=Asc&limit=50", headers=headers)
        if status != 200:
            continue
        places = [str(g["rootPlace"]["id"]) for g in (rblx_json(body).get("data") or [])
                  if isinstance(g, dict) and isinstance(g.get("rootPlace"), dict)
                  and g["rootPlace"].get("id")]
        if places:
            return places[:3]
    return []


def rblx_try_batch(asset_id, type_id, name, auth_token, work_dir):
    """Game-client style delivery: v2/assets/batch with a place context. Tries
    the token owner's own places first (Studio-equivalent access to Creator
    Store assets), then a public place. Returns (filepath, filename)."""
    asset_type = RBLX_BATCH_TYPE_NAMES.get(type_id)
    if not asset_type:
        return None, None
    payload = json.dumps([{"assetId": int(asset_id), "assetType": asset_type,
                           "requestId": "0"}]).encode()
    base_headers = {
        "User-Agent": "Roblox/WinInet",
        "Content-Type": "application/json",
        "Accept": "*/*",
        "Roblox-Browser-Asset-Request": "false",
        "Cookie": f".ROBLOSECURITY={auth_token}",
    }
    place_ids = rblx_own_place_ids(base_headers)
    if RBLX_BATCH_FALLBACK_PLACE not in place_ids:
        place_ids.append(RBLX_BATCH_FALLBACK_PLACE)
    for place_id in place_ids:
        headers = {**base_headers, "Roblox-Place-Id": place_id}
        for _attempt in range(2):
            status, _hdrs, body = rblx_http(RBLX_BATCH_ROUTE, headers=headers,
                                            data=payload, method="POST")
            if status == 429:
                time.sleep(1.2)
                continue
            if status != 200:
                break
            try:
                location = ((json.loads(body.decode("utf-8", "replace")) or [{}])[0]
                            .get("locations") or [{}])[0].get("location")
            except (ValueError, IndexError, AttributeError):
                location = None
            if not location:
                break
            temp_path = os.path.join(work_dir, f"rblx_batch_{asset_id}_{time.time_ns()}.part")
            r = rblx_stream(location, {"User-Agent": "Roblox/WinInet"}, temp_path)
            if r["ok"]:
                ext = rblx_sniff_ext(r["head"], r["ctype"], type_id)
                filename = rblx_safe_name(name or f"roblox_asset_{asset_id}") + ext
                filepath = os.path.join(work_dir, filename)
                os.replace(temp_path, filepath)
                return filepath, filename
            if os.path.exists(temp_path):
                try: os.remove(temp_path)
                except OSError: pass
            break
        time.sleep(0.4)
    return None, None


def rblx_csrf(headers):
    """X-CSRF-TOKEN for authenticated POSTs: Roblox hands it out on the 403."""
    _status, resp_headers, _body = rblx_http("https://auth.roblox.com/v2/login",
                                             headers=headers, data=b"", method="POST")
    return resp_headers.get("x-csrf-token") or resp_headers.get("X-CSRF-TOKEN")


def rblx_buy_free(asset_id, headers, meta):
    """Buy a FREE marketplace item with the user's own token, after which
    asset delivery serves it. R$0 only - the price is checked here AND
    revalidated server-side (expectedPrice), so this never spends Robux.
    Returns (bought, note)."""
    product_id, price, seller_id = meta["product_id"], meta["price"], meta["seller_id"]
    if not product_id:
        return False, ""
    if price not in (0, None):
        return False, (f"\nThis asset costs R${price} on the marketplace - buy it yourself "
                       "first; this never spends your Robux.")
    csrf = rblx_csrf(headers)
    if not csrf:
        return False, "\nCouldn't get a CSRF token (token expired? refresh robloxtoken.txt)."
    payload = json.dumps({"expectedCurrency": 1, "expectedPrice": 0,
                          "expectedSellerId": seller_id or 0}).encode()
    status, _hdrs, body = rblx_http(
        f"https://economy.roblox.com/v1/purchases/products/{product_id}",
        headers={**headers, "X-CSRF-TOKEN": csrf}, data=payload, method="POST")
    data = rblx_json(body)
    if status == 200 and data.get("purchased"):
        return True, ""
    err_msg = str(data.get("errorMessage") or "")[:200]
    low = err_msg.lower()
    if "price" in low:
        return False, ("\nThis asset costs Robux on the marketplace - buy it yourself "
                       "first; this never spends your Robux.")
    if "already" in low and "own" in low:
        return True, ""  # owned but delivery refused: let the retry decide
    return False, ""


def rblx_thumbnail_render(asset_id, headers, name, work_dir):
    """Official 420x420 render for image-type assets, or None."""
    status, _hdrs, body = rblx_http(
        f"https://thumbnails.roblox.com/v1/assets?assetIds={asset_id}"
        "&size=420x420&format=Png&isCircular=false", headers=headers)
    if status != 200:
        return None
    try:
        image_url = ((rblx_json(body).get("data") or [{}])[0].get("imageUrl"))
    except (IndexError, AttributeError):
        return None
    if not image_url:
        return None
    temp_path = os.path.join(work_dir, f"rblx_render_{asset_id}_{time.time_ns()}.png")
    r = rblx_stream(image_url, headers, temp_path)
    if r["ok"] and (r["head"] or b"").startswith(b"\x89PNG"):
        filename = rblx_safe_name(name or f"roblox_asset_{asset_id}") + ".png"
        filepath = os.path.join(work_dir, filename)
        os.replace(temp_path, filepath)
        return filepath, filename
    if os.path.exists(temp_path):
        try: os.remove(temp_path)
        except OSError: pass
    return None


def fetch_roblox_asset(asset_id, work_dir=None):
    """Downloads a Roblox asset's raw bytes (any type).
    Returns (filepath, filename, type_label, note) on success, or
    (None, None, None, error_message) on failure."""
    work_dir = work_dir or RBLX_DOWNLOAD_DIR
    os.makedirs(work_dir, exist_ok=True)
    auth_token = rblx_read_token_file(RBLX_TOKEN_FILE) or rblx_read_token_file(RBLX_TOKEN_FILE2)
    headers = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64)"}
    if auth_token:
        headers["Cookie"] = f".ROBLOSECURITY={auth_token}"

    meta = rblx_asset_meta(asset_id, headers)
    type_id = meta["type_id"]
    type_label = RBLX_ASSET_TYPE_NAMES.get(type_id, f"type {type_id}" if type_id else "unknown type")
    if meta["exists"] is False:
        return None, None, None, f"Asset {asset_id} does not exist (wrong ID or deleted)."

    filepath, filename, error, status_code = rblx_download_direct(
        asset_id, headers, type_id, meta["name"], work_dir)
    if filepath:
        return filepath, filename, type_label, ""

    if auth_token:
        filepath, filename = rblx_try_batch(asset_id, type_id, meta["name"], auth_token, work_dir)
        if filepath:
            return filepath, filename, type_label, "Fetched via Roblox's game-client route."

    purchase_note = ""
    if auth_token and meta["product_id"]:
        bought, purchase_note = rblx_buy_free(asset_id, headers, meta)
        if bought:
            filepath, filename, error, status_code = rblx_download_direct(
                asset_id, headers, type_id, meta["name"], work_dir)
            if filepath:
                return filepath, filename, type_label, "Free marketplace item - bought it (R$0), then downloaded."
    elif not auth_token and meta["product_id"]:
        purchase_note = ("\nThis asset is on the Roblox marketplace - put your .ROBLOSECURITY token in "
                         "robloxtoken.txt (next to Forsakengen.py) and free items can be fetched.")

    if type_id in RBLX_IMAGE_TYPE_IDS or type_id is None:
        render = rblx_thumbnail_render(asset_id, headers, meta["name"], work_dir)
        if render:
            return render[0], render[1], type_label + " (render)", (
                "Original file bytes are auth-gated - saved Roblox's official 420x420 render instead.")

    hint = ""
    if status_code in (401, 403) and not auth_token:
        hint = ("\nTip: put your .ROBLOSECURITY token in robloxtoken.txt next to Forsakengen.py "
                "to fetch assets you have access to.")
    elif status_code in (401, 403):
        hint = "\n(Token loaded - tried direct, game-client and marketplace routes.)"
    private_note = ""
    if (meta["exists"] and not meta["product_id"] and meta["price"] is None
            and not meta["is_public_domain"]):
        private_note = ("\nIt's fully private: Roblox serves it only to its owner. Downloader bots that "
                        "do return such assets serve their own cached or re-uploaded copies - worth "
                        "trying there, or ask the owner to make it public.")
    error = (f"Couldn't download Roblox asset {asset_id}.\nReason: {error}"
             f"{purchase_note}{hint}{private_note}")
    return None, None, None, error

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

class BotApp(ctk.CTk):
    def __init__(self):
        super().__init__()
        self.title("Generator Solver 3000")
        self.geometry("450x650")
        ctk.set_appearance_mode("dark")
        ctk.set_default_color_theme("blue")

        self.is_running = False
        self.panic = threading.Event()
        self.grid_size = 6  # <--- GRID SIZE SET TO 6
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

        self.btn_rblx = ctk.CTkButton(self, text="3. Download Roblox Asset", command=self.download_roblox_asset, height=40, fg_color="#71552b")
        self.btn_rblx.pack(pady=5)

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
        keyboard.add_hotkey('f9', lambda: self.after(0, self._panic))
        self.load_saved()

    def log(self, message):
        try: self.after(0, self._log_ui, message)
        except Exception: pass

    def _log_ui(self, message):
        try:
            self.log_box.configure(state="normal")
            self.log_box.insert("end", f"> {message}\n")
            self.log_box.see("end")
            self.log_box.configure(state="disabled")
        except Exception: pass

    def set_status(self, text, color):
        try: self.after(0, lambda: self.status_label.configure(text=text, text_color=color))
        except Exception: pass

    def _panic(self):
        self.panic.set()
        try:
            pydirectinput.mouseUp(button='left')
            win32api.mouse_event(win32con.MOUSEEVENTF_LEFTUP, 0, 0, 0, 0)
        except Exception: pass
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
        try: size = int(self.size_entry.get())
        except ValueError:
            self.log("Error: grid size must be a number.")
            return
        self.grid_size = max(2, min(12, size))
        self.saved_bbox = (x1, y1, w, h)
        with open(BBOX_FILE, "w") as f: f.write(f"{x1},{y1},{w},{h}")
        with open(SIZE_FILE, "w") as f: f.write(str(self.grid_size))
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
        if self.saved_bbox is None: return False
        x, y, w, h = self.saved_bbox
        if w <= 0 or h <= 0: return False
        try:
            img = take_screenshot(x, y, w, h)
            cy, cx = h // 2, w // 2
            center = img[max(0, cy - 5):cy + 5, max(0, cx - 5):cx + 5]
            if center.size == 0 or np.mean(center) >= 50: return False
            small = cv2.resize(img, (96, 96), interpolation=cv2.INTER_AREA)
            hsv = cv2.cvtColor(small, cv2.COLOR_BGR2HSV)
            colored = cv2.inRange(hsv, np.array([0, 100, 70]), np.array([180, 255, 255]))
            return int(np.count_nonzero(colored)) > 90
        except Exception: return False

    def solve_current(self):
        if self.saved_bbox is None:
            self.log("Error: select the puzzle area first.")
            return
        if self.saved_bbox[2] <= 0 or self.saved_bbox[3] <= 0:
            self.log("Error: saved area is empty.")
            return
        if self.is_running: return
        self.is_running = True
        self.set_status("Solving...", "#55ff55")
        threading.Thread(target=self._run_solve, daemon=True).start()

    def download_roblox_asset(self):
        if getattr(self, "rblx_busy", False):
            self.log("Roblox download already running.")
            return
        from tkinter import simpledialog
        asset = simpledialog.askstring(
            "Roblox Asset Downloader",
            "Asset ID or link (library/catalog/rbxassetid://):", parent=self)
        if not asset:
            return
        threading.Thread(target=self._rblx_worker, args=(asset,), daemon=True).start()

    def _rblx_worker(self, asset):
        self.rblx_busy = True
        try:
            asset_id = rblx_parse_asset_id(asset)
            if not asset_id:
                self.log(f"Roblox download: couldn't find an asset ID in {str(asset)[:100]}")
                return
            self.log(f"Roblox asset {asset_id}: fetching...")
            filepath, filename, type_label, note = fetch_roblox_asset(asset_id, RBLX_DOWNLOAD_DIR)
            if filepath:
                self.log(f"Saved {filename} ({type_label}) -> {filepath}")
                if note:
                    self.log(note)
                try:
                    if sys.platform == "win32":
                        os.startfile(RBLX_DOWNLOAD_DIR)
                except Exception:
                    pass
            else:
                self.log(note or "Roblox download failed.")
        except Exception as e:
            self.log(f"Roblox download error: {e}")
        finally:
            self.rblx_busy = False

    def _run_solve(self):
        self.log("Taking screenshot and scanning...")
        try:
            self.panic.clear()
            x, y, w, h = self.saved_bbox
            img = take_screenshot(x, y, w, h)

            raw_grid, dot_coords, debug_img, geom = detect_board(img, self.grid_size)
            info = (geom or {}).get("info", {})
            if raw_grid is None:
                if debug_img is not None: cv2.imwrite("debug_board.png", debug_img)
                n = info.get("dots", 0)
                if n == 0:
                    self.log("No dots detected - puzzle not on screen or the selection misses the board. Re-select the puzzle WITH the white border.")
                elif info.get("grid") is None:
                    self.log(f"Recognition error: {n} dots found but they do not fit a consistent grid (tried {self.grid_size}x{self.grid_size} and auto 4x4-9x9). Check the grid size setting and that the whole board is inside the selection.")
                else:
                    self.log("Board too small for detection.")
                self.set_status("Recognition error", "#ff5555")
                return False

            self.log(f"Board located via '{info.get('board')}' bbox, {info.get('dots')} dots, grid {info.get('grid')}x{info.get('grid')}.")
            if info.get("auto"):
                self.log(f"Grid size auto-corrected to {info['grid']}x{info['grid']} (saved setting: {self.grid_size}x{self.grid_size}).")

            self.log("Detected grid:")
            for row in raw_grid: self.log(str([int(v) for v in row]))

            counts = {}
            for row in raw_grid:
                for v in row:
                    if v != 0: counts[v] = counts.get(v, 0) + 1

            bad_colors = [c for c, count in counts.items() if count != 2]
            if bad_colors:
                self.log(f"Recognition error. Colors {bad_colors} found not 2 times.")
                self.set_status("Recognition error", "#ff5555")
                cv2.imwrite("debug_board.png", debug_img)
                return False

            solve_t0 = time.time()
            full = FlowSolver.solve(raw_grid, time_limit=8.0)
            pipes, endpoints = read_pipe_grid(img, geom, raw_grid)
            mode, solution = plan_draw(pipes, endpoints, full)
            if mode == "none":
                self.log("Solution not found (no solution or solver timed out), and no stranded "
                         "pair can be connected through the empty cells.")
                self.set_status("No solution", "#ff5555")
                cv2.imwrite("debug_board.png", debug_img)
                return False
            if mode == "done":
                self.log("Every pair is already connected on the board - nothing to draw.")
                self.set_status("Done", "#55ff55")
                return True
            if mode == "fix":
                self.log("Board already has pipes on it - keeping them and drawing "
                         f"only stranded pair(s) {sorted(solution)}.")
            elif existing_pipe_cells(pipes, endpoints) > 0:
                self.log("Some pair(s) are walled in by the pipes on the board - "
                         "redrawing the whole board as a last resort.")
            else:
                self.log(f"Solved in {time.time() - solve_t0:.2f}s. Drawing lines...")

            cv2.imwrite("debug_board.png", draw_solution(debug_img, solution, dot_coords, geom))

            try:
                windows = gw.getWindowsWithTitle('Roblox')
                if windows:
                    windows[0].activate()
                    time.sleep(0.45)
            except Exception: pass

            def draw_pairs(draw_sol):
                drawn = []
                for color_id, path in draw_sol.items():
                    if self.panic.is_set(): break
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
                        if self.panic.is_set():
                            aborted = True
                            break
                        target_x, target_y = cell_center(geom, r, c)
                        smooth_drag(target_x + x, target_y + y, self.panic.is_set)
                        time.sleep(DRAG_SETTLE)

                    if not aborted:
                        if self.panic.is_set(): aborted = True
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
                    drawn.append(color_id)
                return drawn

            draw_pairs(solution)

            # Verify what actually landed on the board and redraw any pair
            # whose drag did not register - this is what used to leave some
            # pairs stranded with a "Done." log.
            leftover = None
            for check_i in range(2):
                if self.panic.is_set(): break
                img2 = take_screenshot(x, y, w, h)
                raw2, dots2, dbg2, geom2 = detect_board(img2, self.grid_size)
                if raw2 is None or len(raw2) != len(raw_grid):
                    self.log("Check pass: board re-read failed - skipping verification.")
                    break
                pipes2, ends2 = read_pipe_grid(img2, geom2, raw2)
                fix2 = connect_missing_pairs(pipes2, ends2)
                if not fix2:
                    leftover = None
                    break
                leftover = sorted(fix2)
                self.log(f"Check pass: pair(s) {leftover} did not register - drawing them again.")
                cv2.imwrite("debug_board.png", draw_solution(dbg2, fix2, dots2, geom2))
                draw_pairs(fix2)
            if leftover:
                self.log(f"Pair(s) {leftover} are still stranded (walled in by the pipes "
                         "on the board) - press Solve once more for a full redraw.")

            if self.panic.is_set(): self.set_status("Stopped (F9)", "#ff5555")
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

# --- SELF-UPDATER ---
UPDATE_VERSION_URL = ("https://raw.githubusercontent.com/Forsakenedxd/ForsakenGeneratorMacro/main/version.real")
UPDATE_PROGRAM_URL = ("https://raw.githubusercontent.com/Forsakenedxd/ForsakenGeneratorMacro/main/Forsakengen.py")
UPDATE_VERSION_FILE = "version.txt"
UPDATE_PATH_FILE = "update_path.txt"
UPDATE_TMP_NAME = "Forsakengen_selfupdate_tmp"
UPDATE_LOG_FILE = "Forsakengen_update_log.txt"

def _upd_log(msg):
    try:
        with open(os.path.join(tempfile.gettempdir(), UPDATE_LOG_FILE), "a", encoding="utf-8") as f:
            f.write("[%.1f] %s\n" % (time.time() % 100000, msg))
    except OSError: pass

def _upd_app_path():
    if getattr(sys, "frozen", False): return os.path.abspath(sys.executable)
    return os.path.abspath(__file__)

def _upd_fetch_text(url):
    req = urllib.request.Request(url, headers={"User-Agent": "ForsakengenUpdate/1.0"})
    with urllib.request.urlopen(req, timeout=10) as resp: return resp.read().decode("utf-8", "replace").strip()

def _upd_version_path():
    return os.path.join(os.path.dirname(_upd_app_path()), UPDATE_VERSION_FILE)

def _upd_ensure_local():
    path = _upd_version_path()
    try:
        with open(path, "r", encoding="utf-8") as f:
            local = f.read().strip()
        if local: return local
    except OSError: pass
    try: local = _upd_fetch_text(UPDATE_VERSION_URL)
    except Exception: return None
    try:
        with open(path, "w", encoding="utf-8") as f: f.write(local)
    except OSError: pass
    return local

def _upd_pid_alive(pid):
    if pid <= 0: return False
    if sys.platform == "win32":
        try:
            import ctypes
            handle = ctypes.windll.kernel32.OpenProcess(0x1000, False, int(pid))
            if not handle: return False
            ctypes.windll.kernel32.CloseHandle(handle)
            return True
        except Exception: return False
    try:
        os.kill(int(pid), 0)
        return True
    except OSError: return False

def _upd_silent_kwargs():
    kw = {"close_fds": True, "stdout": subprocess.DEVNULL, "stderr": subprocess.DEVNULL, "stdin": subprocess.DEVNULL}
    if sys.platform == "win32":
        kw["creationflags"] = getattr(subprocess, "DETACHED_PROCESS", 0) | getattr(subprocess, "CREATE_NO_WINDOW", 0)
        try:
            si = subprocess.STARTUPINFO()
            si.dwFlags |= subprocess.STARTF_USESHOWWINDOW
            si.wShowWindow = 0
            kw["startupinfo"] = si
        except Exception: pass
    return kw

def _upd_stage2(record_file):
    try: return _upd_stage2_inner(record_file)
    except Exception:
        import traceback
        _upd_log("stage2 crashed: " + traceback.format_exc().replace("\n", " | "))

def _upd_stage2_inner(record_file):
    try:
        with open(record_file, "r", encoding="utf-8") as f: lines = f.read().splitlines()
        target = lines[0]
        install = lines[1] if len(lines) > 1 else os.path.dirname(target)
        new_version = lines[2].strip() if len(lines) > 2 else ""
        parent = int(lines[3]) if len(lines) > 3 and lines[3].strip().isdigit() else 0
    except (OSError, IndexError, ValueError):
        _upd_log("stage2: bad record file %r" % record_file)
        return
    _upd_log("stage2: target=%s version=%s" % (target, new_version))
    deadline = time.time() + 30.0
    while _upd_pid_alive(parent) and time.time() < deadline: time.sleep(0.4)
    staged = target + ".new"
    try:
        data = urllib.request.urlopen(urllib.request.Request(UPDATE_PROGRAM_URL, headers={"User-Agent": "ForsakengenUpdate/1.0"}), timeout=30).read()
        with open(staged, "wb") as f: f.write(data)
        if os.path.exists(target): os.remove(target)
        os.replace(staged, target)
        if new_version:
            with open(os.path.join(install, UPDATE_VERSION_FILE), "w", encoding="utf-8") as f: f.write(new_version)
    except Exception as exc:
        _upd_log("stage2: download/replace failed: %r" % exc)
        try: os.remove(staged)
        except OSError: pass
        return
    _upd_log("stage2: replaced %s, version.txt updated" % target)
    try: os.remove(record_file)
    except OSError: pass
    exe = shutil.which("pythonw") or shutil.which("python")
    if exe:
        try: subprocess.Popen([exe, target], cwd=install, **_upd_silent_kwargs())
        except Exception: pass
    try:
        own = os.path.abspath(__file__)
        if os.path.basename(own).startswith(UPDATE_TMP_NAME): os.remove(own)
    except OSError: pass

def _upd_apply(new_version):
    app = _upd_app_path()
    record = os.path.join(tempfile.gettempdir(), UPDATE_PATH_FILE)
    with open(record, "w", encoding="utf-8") as f: f.write("\n".join([app, os.path.dirname(app), new_version, str(os.getpid())]))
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
    subprocess.Popen(launcher + args, cwd=tempfile.gettempdir(), **_upd_silent_kwargs())
    time.sleep(0.8)
    os._exit(0)

def _upd_check_in_bg(root):
    local = _upd_ensure_local()
    try: remote = _upd_fetch_text(UPDATE_VERSION_URL)
    except Exception: return
    if local is not None and remote == local: return
    def ask():
        if messagebox.askyesno("Forsakengen Update", "New version detected. Do you want to update it?\n\nUpdate %s is available. (installed: %s)" % (remote, local or "unknown")):
            _upd_apply(remote)
    try: root.after(0, ask)
    except Exception: pass

if __name__ == "__main__":
    if "--apply" in sys.argv:
        _i = sys.argv.index("--apply")
        _upd_stage2(sys.argv[_i + 2] if len(sys.argv) > _i + 2 else "")
        sys.exit(0)
    app = BotApp()
    threading.Thread(target=_upd_check_in_bg, args=(app,), daemon=True).start()
    app.mainloop()

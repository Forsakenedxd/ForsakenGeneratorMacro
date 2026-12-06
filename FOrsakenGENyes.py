import cv2
import numpy as np
import pyautogui
import time
import random
import sys
import os
import threading
import tkinter as tk
import customtkinter as ctk
import pygetwindow as gw
import pydirectinput
import win32api
import win32con
import keyboard
import mss

pyautogui.FAILSAFE = False
pydirectinput.FAILSAFE = False
pydirectinput.PAUSE = 0.0

sys.setrecursionlimit(10000)

# --- FILES ---
BBOX_FILE = "saved_bbox.txt"
SIZE_FILE = "saved_size.txt"

# --- FAST SCREENSHOT ---
sct = mss.MSS()

def take_screenshot(x, y, w, h):
    monitor = {"top": y, "left": x, "width": w, "height": h}
    sct_img = sct.grab(monitor)
    return np.array(sct_img)[:, :, :3]

# --- MOVEMENT ---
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

def smooth_drag(target_x, target_y):
    start_x, start_y = win32api.GetCursorPos()
    dist = max(abs(target_x - start_x), abs(target_y - start_y))
    if dist == 0: return
    steps = max(10, int(dist / 8))
    step_x = (target_x - start_x) / steps
    step_y = (target_y - start_y) / steps
    for _ in range(steps):
        pydirectinput.moveRel(int(step_x), int(step_y))
        time.sleep(0.002)
    win32api.SetCursorPos((target_x, target_y))

# --- SOLVER (HANG-PROOF) ---
class FlowSolver:
    @staticmethod
    def solve(grid):
        rows, cols = len(grid), len(grid[0])
        endpoints = {}
        for r in range(rows):
            for c in range(cols):
                val = grid[r][c]
                if val != 0:
                    if val not in endpoints: endpoints[val] = []
                    endpoints[val].append((r, c))

        for color, pts in endpoints.items():
            if len(pts) != 2: return None 

        def get_priority(c):
            p1, p2 = endpoints[c]
            dist = abs(p1[0] - p2[0]) + abs(p1[1] - p2[1])
            return (dist, min(p1[0], p2[0]), min(p1[1], p2[1]))

        colors = sorted(endpoints.keys(), key=get_priority)
        start_time = time.time()

        def get_neighbors(r, c):
            for dr, dc in [(0, 1), (1, 0), (0, -1), (-1, 0)]:
                nr, nc = r + dr, c + dc
                if 0 <= nr < rows and 0 <= nc < cols: yield nr, nc

        def dfs(color_idx):
            if time.time() - start_time > 2.5:
                raise TimeoutError

            if color_idx == len(colors): 
                for r in range(rows):
                    for c in range(cols):
                        if grid[r][c] == 0: 
                            return False
                return True 
                
            color = colors[color_idx]
            start, end = endpoints[color]
            
            def find_paths(curr, visited):
                if time.time() - start_time > 2.5:
                    raise TimeoutError
                if curr == end:
                    yield list(visited)
                    return
                for nr, nc in get_neighbors(*curr):
                    if (nr, nc) not in visited and (grid[nr][nc] == 0 or (nr, nc) == end):
                        visited.add((nr, nc))
                        yield from find_paths((nr, nc), visited)
                        visited.remove((nr, nc))

            for path in find_paths(start, {start}):
                for r, c in path:
                    if grid[r][c] == 0: grid[r][c] = color
                
                if dfs(color_idx + 1): return True
                
                for r, c in path:
                    if (r, c) != start and (r, c) != end: grid[r][c] = 0
            return False

        try:
            if dfs(0):
                paths = {}
                for color in colors:
                    path_cells = [(r, c) for r in range(rows) for c in range(cols) if grid[r][c] == color]
                    if len(path_cells) < 2: return None
                    
                    start_node = endpoints[color][0]
                    sorted_path = [start_node]
                    curr = start_node
                    unvisited = set(path_cells)
                    unvisited.remove(start_node)
                    
                    max_steps = rows * cols
                    steps = 0
                    
                    while unvisited and steps < max_steps:
                        steps += 1
                        found = False
                        for dr, dc in [(0, 1), (1, 0), (0, -1), (-1, 0)]:
                            nxt = (curr[0] + dr, curr[1] + dc)
                            if nxt in unvisited:
                                sorted_path.append(nxt)
                                unvisited.remove(nxt)
                                curr = nxt
                                found = True
                                break
                        if not found:
                            break
                            
                    paths[color] = sorted_path
                return paths
        except TimeoutError:
            return None
            
        return None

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
        self.title("Flow Free Auto-Solver")
        self.geometry("450x650")
        
        ctk.set_appearance_mode("dark")
        ctk.set_default_color_theme("blue")

        self.is_running = False
        self.grid_size = 6
        self.saved_bbox = None

        self.title_label = ctk.CTkLabel(self, text="Flow Free Generator Bot", font=("Arial", 22, "bold"))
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
        self.log_box.insert("0.0", "Attention:\nSelect the puzzle WITH the white border.\nPress F8 to solve.\n\n")
        self.log_box.configure(state="disabled")

        keyboard.add_hotkey('f8', lambda: self.after(0, self.solve_current))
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

    def load_saved(self):
        if os.path.exists(BBOX_FILE) and os.path.exists(SIZE_FILE):
            with open(BBOX_FILE, "r") as f:
                parts = f.read().split(",")
                self.saved_bbox = tuple(int(x) for x in parts)
            with open(SIZE_FILE, "r") as f:
                self.grid_size = int(f.read().strip())
                self.size_entry.delete(0, 'end')
                self.size_entry.insert(0, str(self.grid_size))
            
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

        self.grid_size = int(self.size_entry.get())
        self.saved_bbox = (x1, y1, w, h)

        with open(BBOX_FILE, "w") as f:
            f.write(f"{x1},{y1},{w},{h}")
        with open(SIZE_FILE, "w") as f:
            f.write(str(self.grid_size))

        self.set_status("Scheme saved", "#55ff55")
        self.log(f"Scheme saved: {x1}, {y1}, {w}, {h}. Grid: {self.grid_size}x{self.grid_size}")

    def toggle_auto_solve(self):
        if self.auto_solve_var.get() == "on":
            self.log("Auto Solver turned ON.")
            self.set_status("Scanning...", "#ffaa00")
            threading.Thread(target=self._auto_solve_loop, daemon=True).start()
        else:
            self.log("Auto Solver turned OFF.")
            self.set_status("Idle", "#555555")

    def _auto_solve_loop(self):
        try:
            while self.auto_solve_var.get() == "on":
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
        if self.saved_bbox is None:
            return False
        x, y, w, h = self.saved_bbox
        if w <= 0 or h <= 0:
            return False
        try:
            img = take_screenshot(x + w//2, y + h//2, 10, 10)
            return np.mean(img) < 50
        except:
            return False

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
        
        def reset_flag():
            if self.is_running:
                self.is_running = False
                try:
                    if self.winfo_exists():
                        self.set_status("Timeout - Idle", "#ff5555")
                        self.log("Timeout reached. Resetting bot.")
                except Exception:
                    pass

        threading.Timer(10.0, reset_flag).start()
        threading.Thread(target=self._run_solve, daemon=True).start()

    def _run_solve(self):
        self.log("Taking screenshot and scanning...")
        try:
            x, y, w, h = self.saved_bbox
            img = take_screenshot(x, y, w, h)

            gray = cv2.cvtColor(img, cv2.COLOR_BGR2GRAY)
            _, thresh = cv2.threshold(gray, 150, 255, cv2.THRESH_BINARY)
            contours, _ = cv2.findContours(thresh, cv2.RETR_EXTERNAL, cv2.CHAIN_APPROX_SIMPLE)
            
            best_rect = None
            max_area = 0
            for cnt in contours:
                bx, by, bw, bh = cv2.boundingRect(cnt)
                aspect_ratio = float(bw) / bh
                area = bw * bh
                if 0.8 < aspect_ratio < 1.2 and bw > 200 and bh > 200:
                    if area > max_area:
                        max_area = area
                        best_rect = (bx, by, bw, bh)
            
            if best_rect:
                bx, by, bw, bh = best_rect
                margin_x = int(bw * 0.02)
                margin_y = int(bh * 0.02)
                x += bx + margin_x
                y += by + margin_y
                w = bw - margin_x * 2
                h = bh - margin_y * 2
                self.log("Aligned to white border.")
            else:
                margin_x = int(w * 0.03)
                margin_y = int(h * 0.03)
                x += margin_x
                y += margin_y
                w -= margin_x * 2
                h -= margin_y * 2
                self.log("Border not found, using forced crop.")
                
            img = take_screenshot(x, y, w, h)
            
            cell_w = w / self.grid_size
            cell_h = h / self.grid_size

            raw_grid = np.zeros((self.grid_size, self.grid_size), dtype=int)
            color_to_id = {}
            next_id = 1
            
            debug_img = img.copy()
            dot_coords = {}

            for r in range(self.grid_size):
                for c in range(self.grid_size):
                    cy1, cy2 = int(r * cell_h), int((r+1) * cell_h)
                    cx1, cx2 = int(c * cell_w), int((c+1) * cell_w)
                    
                    cell_img = img[cy1:cy2, cx1:cx2]
                    if cell_img.size == 0: continue

                    hsv_cell = cv2.cvtColor(cell_img, cv2.COLOR_BGR2HSV)
                    
                    mask_colored = cv2.inRange(hsv_cell, np.array([0, 100, 70]), np.array([180, 255, 255]))
                    mask_white_dot = cv2.inRange(hsv_cell, np.array([0, 0, 170]), np.array([180, 70, 255]))
                    mask_dot = cv2.bitwise_or(mask_colored, mask_white_dot)
                    
                    mask_text = cv2.inRange(hsv_cell, np.array([0, 0, 220]), np.array([180, 30, 255]))
                    mask_dot_no_text = cv2.bitwise_and(mask_dot, cv2.bitwise_not(mask_text))
                    
                    if np.sum(mask_dot_no_text > 0) < 50:
                        mask_dot_no_text = mask_dot
                        
                    kernel = np.ones((3,3), np.uint8)
                    mask_dot_no_text = cv2.morphologyEx(mask_dot_no_text, cv2.MORPH_OPEN, kernel)

                    contours, _ = cv2.findContours(mask_dot_no_text, cv2.RETR_EXTERNAL, cv2.CHAIN_APPROX_SIMPLE)
                    
                    if contours:
                        largest_contour = max(contours, key=cv2.contourArea)
                        area = cv2.contourArea(largest_contour)
                        cell_area = cell_w * cell_h
                        
                        if area > cell_area * 0.15:
                            bx, by, bw, bh = cv2.boundingRect(largest_contour)
                            if 0.5 < float(bw) / bh < 2.0: 
                                avg_b, avg_g, avg_r = cv2.mean(cell_img, mask=mask_dot_no_text)[:3]
                                color = (avg_b, avg_g, avg_r)
                                
                                matched = False
                                for existing_color, cid in color_to_id.items():
                                    dist = np.linalg.norm(np.array(color) - np.array(existing_color))
                                    if dist < 55: 
                                        raw_grid[r][c] = cid
                                        matched = True
                                        break
                                
                                if not matched:
                                    color_to_id[color] = next_id
                                    raw_grid[r][c] = next_id
                                    next_id += 1
                                    
                                M = cv2.moments(largest_contour)
                                if M["m00"] != 0:
                                    cx_local = int(M["m10"] / M["m00"])
                                    cy_local = int(M["m01"] / M["m00"])
                                    dot_coords[(r, c)] = (cx1 + cx_local, cy1 + cy_local)
                                else:
                                    dot_coords[(r, c)] = (cx1 + int(cell_w/2), cy1 + int(cell_h/2))
                                    
                                dx, dy = dot_coords[(r, c)]
                                cv2.circle(debug_img, (dx, dy), 3, (0, 255, 0), -1)
                                cv2.rectangle(debug_img, (dx-6, dy-16), (dx+6, dy-4), (int(avg_b), int(avg_g), int(avg_r)), -1)

            for i in range(1, self.grid_size):
                cv2.line(debug_img, (int(i*cell_w), 0), (int(i*cell_w), h), (0, 0, 255), 2)
                cv2.line(debug_img, (0, int(i*cell_h)), (w, int(i*cell_h)), (0, 0, 255), 2)
            cv2.imwrite("debug_board.png", debug_img)

            self.log("Detected grid:")
            for row in raw_grid:
                self.log(str([int(v) for v in row]))

            counts = {}
            for r in range(self.grid_size):
                for c in range(self.grid_size):
                    if raw_grid[r][c] != 0:
                        counts[raw_grid[r][c]] = counts.get(raw_grid[r][c], 0) + 1

            bad_colors = [c for c, count in counts.items() if count != 2]
            if bad_colors:
                self.log(f"Recognition error. Colors {bad_colors} found not 2 times.")
                self.set_status("Recognition error", "#ff5555")
                return False

            solution = FlowSolver.solve(raw_grid)
            if not solution:
                self.log("Solution not found.")
                self.set_status("No solution", "#ff5555")
                return False

            self.log("Solution found. Drawing lines...")

            try:
                windows = gw.getWindowsWithTitle('Roblox')
                if windows:
                    windows[0].activate()
                    time.sleep(0.2) 
            except Exception:
                pass

            all_colors = list(solution.keys())
            
            for i, (color_id, path) in enumerate(solution.items()):
                start_r, start_c = path[0]
                end_r, end_c = path[-1]
                
                start_x, start_y = dot_coords.get((start_r, start_c), (int(x + (start_c * cell_w) + (cell_w / 2)), int(y + (start_r * cell_h) + (cell_h / 2))))
                end_x, end_y = dot_coords.get((end_r, end_c), (int(x + (end_c * cell_w) + (cell_w / 2)), int(y + (end_r * cell_h) + (cell_h / 2))))
                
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

                for j in range(1, len(path) - 1):
                    r, c = path[j]
                    target_x = int(x + (c * cell_w) + (cell_w / 2))
                    target_y = int(y + (r * cell_h) + (cell_h / 2))
                    smooth_drag(target_x, target_y)

                smooth_drag(end_x, end_y)

                pydirectinput.mouseUp(button='left')
                win32api.mouse_event(win32con.MOUSEEVENTF_LEFTUP, 0, 0, 0, 0)
                
                time.sleep(0.05)

            self.log("Done.")
            self.set_status("Done", "#55ff55")
            return True
        except Exception as e:
            self.log(f"Error: {e}")
            self.set_status("Error", "#ff5555")
            return False
        finally:
            self.is_running = False

if __name__ == "__main__":
    app = BotApp()
    app.mainloop()

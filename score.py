"""Local preview for trusted working copies. No Lean execution or approval."""
from pathlib import Path
import sys
import hashlib

root = Path(__file__).resolve().parent / "NILF-Short"
metrics = root / "metrics"
if hashlib.sha256((metrics/"count_lines.py").read_bytes()).hexdigest() != "260dfc663e2f013bcb3b09d63328dc61f4ab74c34a758b4ac23abeaadeb6903e":
    raise SystemExit("Unexpected line counter. Check the baseline tag.")
sys.path.insert(0, str(metrics))
import measure

def main():
    info, scores = measure.stats(root/"lean")
    registered = set((root/"audit/compare/paper-modules.txt").read_text(encoding="utf8").splitlines())
    actual = {m for m in info if measure.group(m) != "base"}
    disk = {".".join(p.relative_to(root/"lean").with_suffix("").parts)
            for p in (root/"lean"/"MathGenome").rglob("*.lean")}
    if registered != actual or disk != set(info):
        raise SystemExit("Changed module inventory or import closure. Review this structural change separately.")
    ref = {"own-union":410057,"union":752698,"checked-union":411022}
    print("\nScope              baseline     current       saved")
    for k,b in ref.items():
        n = scores[k]["score"]
        print(f"{k:16} {b:10,d}  {n:10,d}  {b-n:+10,d}")
    print("Relative to baseline/short-1. Positive saved is shorter. Preview only.")

if __name__ == "__main__":
    main()

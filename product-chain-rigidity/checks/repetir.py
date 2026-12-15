"""Compatibility entry point for the full test suite."""
import subprocess
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O.")
raise SystemExit(subprocess.call([
    sys.executable, "-B", str(Path(__file__).resolve().parents[1] / "verify.py"), "full"
]))

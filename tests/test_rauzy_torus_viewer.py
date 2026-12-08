"""Replay the presentation-layer conformance check in the existing test suite."""
import os
from pathlib import Path
import shutil
import subprocess

import pytest


def test_rauzy_torus_viewer():
    node = shutil.which("node")
    if node is None:
        if os.environ.get("GITHUB_ACTIONS") == "true":
            pytest.fail("Node.js is required for hosted viewer conformance")
        pytest.skip("Node.js unavailable for the diagnostic viewer check")
    root = Path(__file__).resolve().parents[1]
    subprocess.run(
        [node, str(root / "tests/rauzy_torus_viewer.mjs")],
        cwd=root, check=True, timeout=60,
    )

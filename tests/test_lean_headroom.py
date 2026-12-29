"""tools/lean_headroom.sh: exit status, refusal, and use by every full Lean build."""
import os
import re
import subprocess
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
WRAPPER = ROOT / 'tools/lean_headroom.sh'
WORKFLOWS = ROOT / '.github/workflows'
CI = (WORKFLOWS / 'ci.yml').read_text()
CALL = re.compile(r'^\s*(?!- )(.*\./tools/check_lean\.sh.*)$', re.M)
FULL_BUILDS = sorted(p for p in WORKFLOWS.glob('*.yml')
                     if p.name != 'ci.yml' and CALL.search(p.read_text()))


def run(tmp_path, *command, **env):
    """Run the wrapper with a `sudo` that changes nothing."""
    sudo = tmp_path / 'sudo'
    sudo.write_text('#!/bin/sh\n[ "$1" = tee ] && cat > /dev/null\nexit 0\n')
    sudo.chmod(0o755)
    return subprocess.run([WRAPPER, *command], capture_output=True, text=True, timeout=30,
                          env={**os.environ, 'GITHUB_ACTIONS': 'true',
                               'PATH': f'{tmp_path}:{os.environ["PATH"]}', **env})


@pytest.mark.parametrize('status', [0, 1, 137])
def test_the_commands_exit_status_survives(tmp_path, status):
    assert run(tmp_path, 'bash', '-c', f'exit {status}').returncode == status


def test_only_the_commands_output_reaches_stdout(tmp_path):
    result = run(tmp_path, 'printf', '%s|', 'a b', '--flag')
    assert (result.returncode, result.stdout) == (0, 'a b|--flag|')


def test_it_refuses_outside_a_hosted_runner_and_without_a_command(tmp_path):
    assert run(tmp_path, 'true', GITHUB_ACTIONS='').returncode == 2
    assert run(tmp_path).returncode == 2


def test_every_full_build_outside_ci_runs_inside_the_wrapper():
    assert [p.name for p in FULL_BUILDS] == [
        'c4-archived-payload-lean.yml', 'c4-overlap-lean-packets.yml',
        'c4-overlap-lean.yml', 'physical-mass-kernel.yml']
    for path in FULL_BUILDS:
        text = path.read_text()
        assert all(c.startswith('./tools/lean_headroom.sh ./tools/check_lean.sh')
                   for c in CALL.findall(text)), path.name
        assert text.count("- 'tools/lean_headroom.sh'") == text.count("- 'tools/check_lean.sh'") > 0


@pytest.mark.parametrize('setting', [
    'cg=/sys/fs/cgroup/psc-lean-build',
    'echo 12G | sudo tee "$cg/memory.high"',
    'echo 20 | sudo tee "$cg/cpu.weight"',
    'size=$(( size > 16 ? 16 : size ))',
    'reserve=30',
    'echo -1000 | sudo tee "/proc/$pid/oom_score_adj"',
])
def test_limits_match_the_pinned_ci_job(setting):
    assert setting in CI and setting in WRAPPER.read_text()

#!/usr/bin/env python3
"""Route-consultation evidence gate; not a mathematical correctness checker."""
import argparse
import json
import subprocess
import sys
from pathlib import PurePosixPath

RECEIPTS = 'docs/route-preflights/'
RESEARCH = ('docs/', 'archive/', 'manuscripts/', 'proof/', 'kernel/',
            'oracles/', 'reference/', 'experiments/', 'evidence/', 'sources/',
            'tools/', 'tests/')
RESEARCH_FILES = ('README.md', 'README.llm.txt', 'AGENTS.md',
                  'claim_governance.toml', 'research_evidence_policy.toml')
GROUPS = ('roadmaps', 'canonical', 'archives', 'governance', 'implementation')
FIELDS = ('target', 'decision', 'reuse', 'missing_lemma', 'negative_controls',
          'acceptance', 'status_boundary', 'parallel_review')


def git(*args):
    return subprocess.check_output(['git', *args], stderr=subprocess.DEVNULL)


def sha(ref):
    return git('rev-parse', '--verify', ref + '^{commit}').decode().strip()


def paths(raw):
    return [p.decode() for p in raw.split(b'\0') if p]


def research(path):
    return (path in RESEARCH_FILES or path.startswith(RESEARCH)) and not path.startswith(RECEIPTS)


def substantive(value):
    return isinstance(value, str) and len(value.strip()) >= 20


def valid_path(path):
    return (isinstance(path, str) and bool(path) and not path.startswith('/')
            and '..' not in PurePosixPath(path).parts and ':' not in path
            and '\n' not in path)


def check(base, head=None, index=False):
    base = sha(base)
    tip = sha('HEAD' if index else head)
    # A stale branch cannot claim a consultation of the current target.
    git('merge-base', '--is-ancestor', base, tip)
    diff = ['diff', '--no-renames', '--name-only', '-z']
    changed = paths(git(*diff, '--cached', base) if index else git(*diff, base, tip))
    affected = {p for p in changed if research(p)}
    if not affected:
        print('No research-route changes; preflight receipt not required.')
        return
    receipt_paths = [p for p in changed if p.startswith(RECEIPTS) and p.endswith('.json')]
    covered = set()
    for path in receipt_paths:
        data = json.loads(git('show', ':' + path if index else tip + ':' + path))
        if data.get('version') != 1 or data.get('base') != base:
            raise ValueError(f'{path}: stale or invalid baseline; refresh consultation')
        for field in FIELDS:
            if not substantive(data.get(field)):
                raise ValueError(f'{path}: missing substantive {field}')
        if data.get('disposition') not in ('reuse', 'extend', 'redirect', 'new', 'repair', 'stop'):
            raise ValueError(f'{path}: invalid disposition')
        terms = data.get('search_terms')
        if not isinstance(terms, list) or len(terms) < 2 or not all(isinstance(t, str) and t.strip() for t in terms):
            raise ValueError(f'{path}: record at least two whole-tree search terms')
        sources = data.get('sources')
        if not isinstance(sources, dict) or set(sources) != set(GROUPS):
            raise ValueError(f'{path}: all five consultation groups required')
        for group, entries in sources.items():
            if not isinstance(entries, list) or not entries:
                raise ValueError(f'{path}: empty consultation group {group}')
            for entry in entries:
                source, needle = entry.get('path'), entry.get('needle')
                if not valid_path(source) or not isinstance(needle, str) or not needle.strip() or not substantive(entry.get('finding')):
                    raise ValueError(f'{path}: invalid source/finding in {group}')
                content = git('show', base + ':' + source)
                if needle.encode() not in content:
                    raise ValueError(f'{path}: source anchor absent at base: {source}')
        scope = data.get('scope')
        if not isinstance(scope, list) or not scope or not all(valid_path(p) for p in scope):
            raise ValueError(f'{path}: invalid scope')
        if any(p.rstrip('/') in {'.', *(prefix.rstrip('/') for prefix in RESEARCH)} for p in scope):
            raise ValueError(f'{path}: scope must be more specific than a research root')
        covered.update(p for p in affected if any(p == s or (s.endswith('/') and p.startswith(s)) for s in scope))
    missing = affected - covered
    if missing:
        raise ValueError('missing current-base consultation receipt for: ' + ', '.join(sorted(missing)))
    print(f'Route preflight passed: {len(affected)} research paths, base {base}.')


def scan(base, terms):
    base = sha(base)
    print('Consulted tree:', base)
    print('Top-level inventory:')
    print(git('ls-tree', '--name-only', base).decode(), end='')
    print('Recent changes:')
    print(git('log', '-12', '--oneline', base).decode(), end='')
    for term in terms:
        print('Whole-tree matches for:', term)
        proc = subprocess.run(['git', 'grep', '-I', '-l', '-i', '-F', '-e', term, base], capture_output=True, text=True)
        if proc.returncode not in (0, 1):
            raise ValueError('git grep failed: ' + proc.stderr)
        print(proc.stdout or '(no tracked text matches)', end='\n')
    print('Read the matches and relevant non-matches; separately inspect current PRs/issues. Record findings in a receipt before proof work.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    s = sub.add_parser('scan')
    s.add_argument('--base', required=True)
    s.add_argument('terms', nargs='+')
    c = sub.add_parser('check')
    c.add_argument('--base', required=True)
    mode = c.add_mutually_exclusive_group(required=True)
    mode.add_argument('--head')
    mode.add_argument('--index', action='store_true')
    args = parser.parse_args()
    try:
        if args.command == 'scan':
            scan(args.base, args.terms)
        else:
            check(args.base, args.head, args.index)
    except (ValueError, TypeError, AttributeError, subprocess.CalledProcessError, OSError) as exc:
        print('Route preflight refused:', exc, file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())

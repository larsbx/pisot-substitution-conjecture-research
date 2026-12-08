import json
import subprocess
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).with_name('route_preflight.py')


class RoutePreflightTests(unittest.TestCase):
    def test_gate(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            def git(*args):
                return subprocess.check_output(['git', *args], cwd=root, stderr=subprocess.DEVNULL).decode().strip()

            def gate(*args):
                return subprocess.run(['python3', str(SCRIPT), 'check', '--base', base, *args], cwd=root, capture_output=True, text=True)

            git('init', '-q')
            git('config', 'user.email', 'test@example.invalid')
            git('config', 'user.name', 'Fixture')
            (root / 'source.txt').write_text('existing theorem anchor\n')
            git('add', '.')
            git('commit', '-qm', 'baseline')
            base = git('rev-parse', 'HEAD')
            self.assertEqual(gate('--index').returncode, 0)
            (root / 'archive').mkdir()
            (root / 'archive/new.lean').write_text('candidate\n')
            git('add', '.')
            self.assertNotEqual(gate('--index').returncode, 0)
            receipt = root / 'docs/route-preflights/test.json'
            receipt.parent.mkdir(parents=True)
            record = {k: 'Substantive consultation evidence for ' + k for k in ('target', 'decision', 'reuse', 'missing_lemma', 'negative_controls', 'acceptance', 'status_boundary', 'parallel_review')}
            record.update(version=1, base=base, disposition='extend', search_terms=['theorem', 'defect'], scope=['archive/new.lean'], sources={g: [{'path': 'source.txt', 'needle': 'theorem anchor', 'finding': 'Existing source matches this obligation.'}] for g in ('roadmaps', 'canonical', 'archives', 'governance', 'implementation')})

            def stage():
                receipt.write_text(json.dumps(record))
                git('add', '.')

            stage()
            self.assertEqual(gate('--index').returncode, 0)
            # The index, not unstaged edits, is the proposed commit.
            receipt.write_text('{}')
            self.assertEqual(gate('--index').returncode, 0)
            stage()
            missing_group = record['sources'].pop('archives')
            stage()
            self.assertNotEqual(gate('--index').returncode, 0)
            record['sources']['archives'] = missing_group
            stage()
            record['base'] = '0' * 40
            stage()
            self.assertNotEqual(gate('--index').returncode, 0)
            record['base'] = base
            record['sources']['canonical'][0]['needle'] = 'substituted anchor'
            stage()
            self.assertNotEqual(gate('--index').returncode, 0)
            record['sources']['canonical'][0]['needle'] = 'theorem anchor'
            record['scope'] = ['archive/']
            stage()
            self.assertNotEqual(gate('--index').returncode, 0)
            record['scope'] = ['archive/new.lean']
            stage()
            (root / 'archive/omitted.lean').write_text('second route\n')
            git('add', '.')
            self.assertNotEqual(gate('--index').returncode, 0)
            git('rm', '-f', 'archive/omitted.lean')
            git('commit', '-qm', 'route with receipt')
            self.assertEqual(gate('--head', 'HEAD').returncode, 0)
            git('rm', str(receipt.relative_to(root)))
            self.assertNotEqual(gate('--index').returncode, 0)


if __name__ == '__main__':
    unittest.main()

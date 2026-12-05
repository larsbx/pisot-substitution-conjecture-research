from psc.rectangle_origin_replay import replay
from mojo_smoke.claims import require_contract

def main() raises:
    replay()
    require_contract("Rectangle-origin finite calibration: positive common periods, actual placed spans and row/column pads, unique shared cut, reducible nonunit and endpoint refusal controls; no governed claim")

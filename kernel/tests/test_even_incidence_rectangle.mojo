from psc.even_incidence_rectangle import replay
from mojo_smoke.claims import require_contract

def main() raises:
    replay()
    require_contract("Even-incidence rectangle finite calibration: matrix/Magnus separation, depth refresh, literal factors and padding controls; no governed claim")

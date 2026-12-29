module

public import Erdos7.SieveScan

@[expose] public section

namespace OddSieve

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 8192 in
theorem scan_eleven : runRank 11 = true := by decide +kernel

end OddSieve

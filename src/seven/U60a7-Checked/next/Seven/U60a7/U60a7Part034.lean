import U60a7Part033
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd Lean.Elab.Command.liftCoreM (U60a7.loadProof "parts/034")

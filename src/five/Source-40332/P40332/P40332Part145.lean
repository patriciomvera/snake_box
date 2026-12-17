import P40332Part144
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd Lean.Elab.Command.liftCoreM (P40332.loadProof "parts/145")

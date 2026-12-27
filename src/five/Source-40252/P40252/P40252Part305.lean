import P40252Part304
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd Lean.Elab.Command.liftCoreM (P40252.loadProof "parts/305")

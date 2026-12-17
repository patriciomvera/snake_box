import P40251Part128
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd Lean.Elab.Command.liftCoreM (P40251.loadProof "parts/129")

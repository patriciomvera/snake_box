import P40251Part206
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd Lean.Elab.Command.liftCoreM (P40251.loadProof "parts/207")

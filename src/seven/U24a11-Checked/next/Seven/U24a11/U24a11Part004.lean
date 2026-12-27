import U24a11Part003
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd Lean.Elab.Command.liftCoreM (U24a11.loadProof "parts/004")

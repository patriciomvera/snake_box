import G11Part092
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd Lean.Elab.Command.liftCoreM (CertG11.loadProof "parts/093")

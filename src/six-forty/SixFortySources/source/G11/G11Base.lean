import G11Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM CertG11.loadBase

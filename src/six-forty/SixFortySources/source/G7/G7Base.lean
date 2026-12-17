import G7Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM CertG7.loadBase

import U24a9Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM U24a9.loadBase

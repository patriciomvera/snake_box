import U60a7Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM U60a7.loadBase

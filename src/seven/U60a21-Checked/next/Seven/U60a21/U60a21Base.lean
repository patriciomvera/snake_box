import U60a21Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM U60a21.loadBase

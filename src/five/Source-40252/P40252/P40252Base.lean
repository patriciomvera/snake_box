import P40252Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM P40252.loadBase

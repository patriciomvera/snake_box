import P40331Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM P40331.loadBase

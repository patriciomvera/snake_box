import Batch25
namespace Cert26.L.Pair25
def ap1 : List Item := [
(545300510,5,0x1dbd571bdeb08,[]),
(545308702,5,0x1bd571bd3708,[]),
(578846750,5,0x1ed571ed3708,[]),
(612401182,5,0x66b8cb708,[]),
(813727774,5,0x1bd571bd3708,[]),
(545292686,4,0x674ee7ad4,[]),
(545300750,4,0xce9dcf7ad4,[]),
(545308942,4,0x6752d72d4,[]),
(545358094,4,0xa6d2b5b,[]),
(545816846,4,0x69dcf7ad4,[]),
(547389710,4,0x675cf7ad4,[]),
(549486862,4,0x34ef7b94,[]),
(578846990,4,0x69dcf7ad4,[]),
(612401422,4,0x5b398d5dee7ad4,[]),
(813728014,4,0x34ef7ad4,[]),
(545294618,2,0x6f598fb52,[]),
(545308954,2,0x37acef52,[]),
(545358106,2,0xad2b5b,[]),
(545816858,2,0x19f7b52,[])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem ap1_ok : ap1.all (passes 2147483649) := by decide +kernel
#print axioms ap1_ok
end Cert26.L.Pair25

import Batch25
namespace Cert26.L.Pair25
def ap3 : List Item := [
(578912524,1,0x2d672ac6d31a5,[]),
(813793548,1,0xb38dbcd5a5,[]),
(545358232,1,0xd25465275b,[]),
(545360152,1,0x48d28eb5e,[]),
(612466968,1,0x6f2ec6f38ce6af7bca55bcd5a5,[]),
(1610645790,5,0x293ade333d6f0,[]),
(1610711070,5,0x275bb1333d6e8,[]),
(1644199966,5,0xae17bd3708,[]),
(1879080990,5,0x571bcb708,[]),
(1610719246,4,0xd670aaa9cc,[]),
(1879146510,4,0xd6549525ac,[]),
(1610711322,2,0x129ca77,[]),
(1611170074,2,0x2b9c6af5a5ed2,[]),
(1614840090,2,0x2b3def52,[]),
(1610713114,2,0x9e7789ef4a,[]),
(1677819930,2,0x13ce52cdb1ca,[]),
(1611235608,1,0x72b2e356ed56f2935ea5,[]),
(679510294,3,0x5a34714f8a5a738c9d0,[]),
(679575828,1,0x1daa71cab538e3,[])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem ap3_ok : ap3.all (passes 2147483649) := by decide +kernel
#print axioms ap3_ok
end Cert26.L.Pair25

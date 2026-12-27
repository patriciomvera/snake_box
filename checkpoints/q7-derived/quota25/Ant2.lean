import Batch25
namespace Cert26.L.Pair25
def ap2 : List Item := [
(549486874,2,0x6f59def52,[]),
(612401434,2,0x32ef7ad2,[]),
(813728026,2,0x359def52,[]),
(545358218,2,0xf2b5cf79c6,[]),
(545360138,2,0x7a5ae79c6,[]),
(545374474,2,0x1ae6ac6,[]),
(612466954,2,0x15e735dc659c6,[]),
(813793546,2,0xf29cd5d9c6,[]),
(545358108,1,0x2b4c3275b,[]),
(545816860,1,0x6b5bd6f31,[]),
(547389724,1,0x5b5adef31,[]),
(549486876,1,0x35adef31,[]),
(578847004,1,0x354dd2b1,[]),
(612401436,1,0x66d3def31,[]),
(813728028,1,0x35adef31,[]),
(545358220,1,0x1675a8ca31a5,[]),
(545360140,1,0x59d6cb1a5,[]),
(545366284,1,0x59ce352a5,[]),
(545374476,1,0x6adaa55a5,[])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 32768 in
theorem ap2_ok : ap2.all (passes 2147483649) := by decide +kernel
#print axioms ap2_ok
end Cert26.L.Pair25

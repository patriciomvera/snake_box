import TripleAHeader
import RupReplay5
namespace TripleARoot
open Wedge CertH7 Q7.OrbitH7
def R00512Words : List Nat := [0x1c80a404e025, 0x14809c04a009, 0x3480a404e025, 0x5480a404e025, 0x1c80c4052027, 0x1880a404e009, 0x3480c4052027, 0x5480c4052027, 0x1c80a404e009, 0x3480e4052027, 0x5480e4052027, 0x3480a404e009, 0x5480a404e009, 0x5481a4052027, 0x1c80c4052025, 0x1880a404a009, 0x3480c4052025, 0x5480c4052025, 0x1c80a404a009, 0x3480e4052025, 0x5480e4052025, 0x3480a404a009, 0x5480a404a009, 0x5481a4052025, 0x1c80c4052009, 0x3480e4062029, 0x5480e4062029, 0x3480c4052009, 0x5480c4052009, 0x5481a4062029, 0x3480e4052009, 0x5480e4052009]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00512Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00512Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00512Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 20 [19, 18, 28] (by decide))
  · exact (up h 20 [19, 18, 4] (by decide))
  · exact (up h 20 [19, 18, 52] (by decide))
  · exact (up h 20 [19, 18, 84] (by decide))
  · exact (up h 20 [19, 24, 28] (by decide))
  · exact (up h 20 [19, 24, 4] (by decide))
  · exact (up h 20 [19, 24, 52] (by decide))
  · exact (up h 20 [19, 24, 84] (by decide))
  · exact (up h 20 [19, 28, 4] (by decide))
  · exact (up h 20 [19, 28, 52] (by decide))
  · exact (up h 20 [19, 28, 84] (by decide))
  · exact (up h 20 [19, 4, 52] (by decide))
  · exact (up h 20 [19, 4, 84] (by decide))
  · exact (up h 20 [19, 52, 84] (by decide))
  · exact (up h 20 [18, 24, 28] (by decide))
  · exact (up h 20 [18, 24, 4] (by decide))
  · exact (up h 20 [18, 24, 52] (by decide))
  · exact (up h 20 [18, 24, 84] (by decide))
  · exact (up h 20 [18, 28, 4] (by decide))
  · exact (up h 20 [18, 28, 52] (by decide))
  · exact (up h 20 [18, 28, 84] (by decide))
  · exact (up h 20 [18, 4, 52] (by decide))
  · exact (up h 20 [18, 4, 84] (by decide))
  · exact (up h 20 [18, 52, 84] (by decide))
  · exact (up h 20 [24, 28, 4] (by decide))
  · exact (up h 20 [24, 28, 52] (by decide))
  · exact (up h 20 [24, 28, 84] (by decide))
  · exact (up h 20 [24, 4, 52] (by decide))
  · exact (up h 20 [24, 4, 84] (by decide))
  · exact (up h 20 [24, 52, 84] (by decide))
  · exact (up h 20 [28, 4, 52] (by decide))
  · exact (up h 20 [28, 4, 84] (by decide))
def R00544Words : List Nat := [0x5481a4072029, 0x5481a4052009, 0x2a00d003801800a4048008, 0x2a00d003801800a404c008, 0x2a00d00380148098048008, 0x2a00d00300148098048008, 0x2a00d003801800a404c024, 0x2a00700300148098048008, 0x1a00700300148098048008, 0x1780b4056023, 0x1d80bc05a02b, 0x3580bc05a02b, 0x5580bc05a02b, 0x1d80b4056023, 0x1680ac04600b, 0x5580b4056023, 0x1d80b405600b, 0x3580ec05a02b, 0x5580ec05a02b, 0x3580b405600b, 0x5580b405600b, 0x5581ac05a02b, 0x1d80bc056023, 0x5580bc056023, 0x3580ec05e02b, 0x5580ec05e02b, 0x1d80ac04600b, 0x5580ec056023, 0x5580ac04600b, 0x3580ec05600b, 0x5580ec05600b, 0x5581ac07602b]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00544Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00544Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00544Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 20 [28, 52, 84] (by decide))
  · exact (up h 20 [4, 52, 84] (by decide))
  · exact (low h 20 [18, 24, 28, 4, 52, 84] (by decide))
  · exact (low h 20 [19, 24, 28, 4, 52, 84] (by decide))
  · exact (low h 20 [19, 18, 28, 4, 52, 84] (by decide))
  · exact (low h 20 [19, 18, 24, 4, 52, 84] (by decide))
  · exact (low h 20 [19, 18, 24, 28, 52, 84] (by decide))
  · exact (low h 20 [19, 18, 24, 28, 4, 84] (by decide))
  · exact (low h 20 [19, 18, 24, 28, 4, 52] (by decide))
  · exact (up h 21 [22, 23, 17] (by decide))
  · exact (up h 21 [22, 23, 29] (by decide))
  · exact (up h 21 [22, 23, 53] (by decide))
  · exact (up h 21 [22, 23, 85] (by decide))
  · exact (up h 21 [22, 17, 29] (by decide))
  · exact (up h 21 [22, 17, 5] (by decide))
  · exact (up h 21 [22, 17, 85] (by decide))
  · exact (up h 21 [22, 29, 5] (by decide))
  · exact (up h 21 [22, 29, 53] (by decide))
  · exact (up h 21 [22, 29, 85] (by decide))
  · exact (up h 21 [22, 5, 53] (by decide))
  · exact (up h 21 [22, 5, 85] (by decide))
  · exact (up h 21 [22, 53, 85] (by decide))
  · exact (up h 21 [23, 17, 29] (by decide))
  · exact (up h 21 [23, 17, 85] (by decide))
  · exact (up h 21 [23, 29, 53] (by decide))
  · exact (up h 21 [23, 29, 85] (by decide))
  · exact (up h 21 [17, 29, 5] (by decide))
  · exact (up h 21 [17, 29, 85] (by decide))
  · exact (up h 21 [17, 5, 85] (by decide))
  · exact (up h 21 [29, 5, 53] (by decide))
  · exact (up h 21 [29, 5, 85] (by decide))
  · exact (up h 21 [29, 53, 85] (by decide))
def R00576Words : List Nat := [0x9502a80d403a01700ac04400a, 0x9502a80d403a01600ac04400a, 0x9502a80d403a01700b005600a, 0x9502a80d402e01600ac04400a, 0x9502a80d403a01700b0056022, 0x9502a807402e01600ac04400a, 0x40412b, 0x40c12b, 0x41812b, 0x41c12b, 0x42812b, 0x42c12b, 0x1880b4056025, 0x1e80c405a02b, 0x1880b405600d, 0x3680c405a02b, 0x5680c405a02b, 0x1e80b4056025, 0x1680ac04a00d, 0x3680b4056025, 0x5680b4056025, 0x1e80b405600d, 0x3680f405a02b, 0x5680f405a02b, 0x3680b405600d, 0x5680b405600d, 0x5681b405a02b, 0x1e80c405a025, 0x1880b404a00d, 0x3680c405a025, 0x5680c405a025, 0x1e80c405a00d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00576Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00576Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00576Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (low h 21 [23, 17, 29, 5, 53, 85] (by decide))
  · exact (low h 21 [22, 17, 29, 5, 53, 85] (by decide))
  · exact (low h 21 [22, 23, 29, 5, 53, 85] (by decide))
  · exact (low h 21 [22, 23, 17, 5, 53, 85] (by decide))
  · exact (low h 21 [22, 23, 17, 29, 53, 85] (by decide))
  · exact (low h 21 [22, 23, 17, 29, 5, 85] (by decide))
  · exact (bitC h 20 0 0 (by decide))
  · exact (bitC h 20 0 1 (by decide))
  · exact (bitC h 20 0 2 (by decide))
  · exact (bitC h 20 0 3 (by decide))
  · exact (bitC h 20 0 4 (by decide))
  · exact (bitC h 20 0 5 (by decide))
  · exact (up h 22 [21, 24, 18] (by decide))
  · exact (up h 22 [21, 24, 30] (by decide))
  · exact (up h 22 [21, 24, 6] (by decide))
  · exact (up h 22 [21, 24, 54] (by decide))
  · exact (up h 22 [21, 24, 86] (by decide))
  · exact (up h 22 [21, 18, 30] (by decide))
  · exact (up h 22 [21, 18, 6] (by decide))
  · exact (up h 22 [21, 18, 54] (by decide))
  · exact (up h 22 [21, 18, 86] (by decide))
  · exact (up h 22 [21, 30, 6] (by decide))
  · exact (up h 22 [21, 30, 54] (by decide))
  · exact (up h 22 [21, 30, 86] (by decide))
  · exact (up h 22 [21, 6, 54] (by decide))
  · exact (up h 22 [21, 6, 86] (by decide))
  · exact (up h 22 [21, 54, 86] (by decide))
  · exact (up h 22 [24, 18, 30] (by decide))
  · exact (up h 22 [24, 18, 6] (by decide))
  · exact (up h 22 [24, 18, 54] (by decide))
  · exact (up h 22 [24, 18, 86] (by decide))
  · exact (up h 22 [24, 30, 6] (by decide))
def R00608Words : List Nat := [0x3680f406202d, 0x5680f406202d, 0x3680c405a00d, 0x5680c405a00d, 0x5681b406202d, 0x1e80b404a00d, 0x3680f405a025, 0x5680f405a025, 0x3680b404a00d, 0x5680b404a00d, 0x5681b405a025, 0x3680f405a00d, 0x5680f405a00d, 0x5681b407a02d, 0x5681b405a00d, 0x2b00d803c01800b404800c, 0x2b00d803c01680a804800c, 0x2b00d803c01800b405400c, 0x2b00d803001680a804800c, 0x2b00d803c01800b4054024, 0x2b007803001680a804800c, 0x1b007803001680a804800c, 0x1880bc05600f, 0x1880bc04e00f, 0x1f80c405e00f, 0x3780c405e00f, 0x1780ac04e00f, 0x1f80bc05600f, 0x3780bc05600f, 0x1f80bc04e00f, 0x3780bc04e00f, 0x3780fc05e00f]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00608Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00608Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00608Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 22 [24, 30, 54] (by decide))
  · exact (up h 22 [24, 30, 86] (by decide))
  · exact (up h 22 [24, 6, 54] (by decide))
  · exact (up h 22 [24, 6, 86] (by decide))
  · exact (up h 22 [24, 54, 86] (by decide))
  · exact (up h 22 [18, 30, 6] (by decide))
  · exact (up h 22 [18, 30, 54] (by decide))
  · exact (up h 22 [18, 30, 86] (by decide))
  · exact (up h 22 [18, 6, 54] (by decide))
  · exact (up h 22 [18, 6, 86] (by decide))
  · exact (up h 22 [18, 54, 86] (by decide))
  · exact (up h 22 [30, 6, 54] (by decide))
  · exact (up h 22 [30, 6, 86] (by decide))
  · exact (up h 22 [30, 54, 86] (by decide))
  · exact (up h 22 [6, 54, 86] (by decide))
  · exact (low h 22 [24, 18, 30, 6, 54, 86] (by decide))
  · exact (low h 22 [21, 18, 30, 6, 54, 86] (by decide))
  · exact (low h 22 [21, 24, 30, 6, 54, 86] (by decide))
  · exact (low h 22 [21, 24, 18, 6, 54, 86] (by decide))
  · exact (low h 22 [21, 24, 18, 30, 54, 86] (by decide))
  · exact (low h 22 [21, 24, 18, 30, 6, 86] (by decide))
  · exact (low h 22 [21, 24, 18, 30, 6, 54] (by decide))
  · exact (up h 23 [24, 21, 7] (by decide))
  · exact (up h 23 [24, 19, 7] (by decide))
  · exact (up h 23 [24, 31, 7] (by decide))
  · exact (up h 23 [24, 7, 55] (by decide))
  · exact (up h 23 [21, 19, 7] (by decide))
  · exact (up h 23 [21, 31, 7] (by decide))
  · exact (up h 23 [21, 7, 55] (by decide))
  · exact (up h 23 [19, 31, 7] (by decide))
  · exact (up h 23 [19, 7, 55] (by decide))
  · exact (up h 23 [31, 7, 55] (by decide))
def R00640Words : List Nat := [0x2b80dc03e01800bc054026, 0x1880bc05a029, 0x2080c405e02d, 0x3880c405e02d, 0x2080c405e029, 0x3880c405e029, 0x38810406202f, 0x2080c405a029, 0x1880b4052011, 0x3880c405a029, 0x5880c405a029, 0x2080c405a011, 0x38810406202d, 0x58810406202d, 0x3880c405a011, 0x5880c405a011, 0x5881c406202d, 0x2080c4052011, 0x388104062029, 0x588104062029, 0x3880c4052011, 0x5881c4062029, 0x388104062011, 0x5881c4082031, 0x9802c00e004001880b0050010, 0x9802c00e004001880b8050010, 0x9802c00e004001880b8058010, 0x9802c00e003101700b0050010, 0x9802c008003101700b0050010, 0x408131, 0x410131, 0x418131]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00640Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00640Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00640Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (low h 23 [24, 21, 19, 31, 55, 87] (by decide))
  · exact (up h 24 [23, 22, 20] (by decide))
  · exact (up h 24 [23, 22, 32] (by decide))
  · exact (up h 24 [23, 22, 56] (by decide))
  · exact (up h 24 [23, 20, 32] (by decide))
  · exact (up h 24 [23, 20, 56] (by decide))
  · exact (up h 24 [23, 32, 56] (by decide))
  · exact (up h 24 [22, 20, 32] (by decide))
  · exact (up h 24 [22, 20, 8] (by decide))
  · exact (up h 24 [22, 20, 56] (by decide))
  · exact (up h 24 [22, 20, 88] (by decide))
  · exact (up h 24 [22, 32, 8] (by decide))
  · exact (up h 24 [22, 32, 56] (by decide))
  · exact (up h 24 [22, 32, 88] (by decide))
  · exact (up h 24 [22, 8, 56] (by decide))
  · exact (up h 24 [22, 8, 88] (by decide))
  · exact (up h 24 [22, 56, 88] (by decide))
  · exact (up h 24 [20, 32, 8] (by decide))
  · exact (up h 24 [20, 32, 56] (by decide))
  · exact (up h 24 [20, 32, 88] (by decide))
  · exact (up h 24 [20, 8, 56] (by decide))
  · exact (up h 24 [20, 56, 88] (by decide))
  · exact (up h 24 [32, 8, 56] (by decide))
  · exact (up h 24 [32, 56, 88] (by decide))
  · exact (low h 24 [22, 20, 32, 8, 56, 88] (by decide))
  · exact (low h 24 [23, 20, 32, 8, 56, 88] (by decide))
  · exact (low h 24 [23, 22, 32, 8, 56, 88] (by decide))
  · exact (low h 24 [23, 22, 20, 8, 56, 88] (by decide))
  · exact (low h 24 [23, 22, 20, 32, 8, 88] (by decide))
  · exact (bitC h 23 0 0 (by decide))
  · exact (bitC h 23 0 1 (by decide))
  · exact (bitC h 23 0 2 (by decide))
def R00672Words : List Nat := [0x41c131, 0x428131, 0x42c131, 0x1d80dc06a033, 0x1b80d4066023, 0x1b80d4066013, 0x5980dc06a033, 0x1d80d4066023, 0x1d80d4066013, 0x5980ec06a033, 0x1a80cc046013, 0x5980d4066023, 0x5980d4066013, 0x1d80dc066023, 0x1d80dc066013, 0x5980ec06e033, 0x1b80cc046013, 0x5980dc066023, 0x5980dc066013, 0x1d80cc046013, 0x5980ec066023, 0x5980ec066013, 0x9902c80e403a01b00cc044012, 0x9902c80e403a01a00cc044012, 0x9902c80e403601a00cc044012, 0x404133, 0x40c133, 0x414133, 0x420133, 0x428133, 0x42c133, 0x1e80e406a033]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00672Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00672Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00672Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (bitC h 23 0 3 (by decide))
  · exact (bitC h 23 0 4 (by decide))
  · exact (bitC h 23 0 5 (by decide))
  · exact (up h 25 [26, 27, 29] (by decide))
  · exact (up h 25 [26, 27, 17] (by decide))
  · exact (up h 25 [26, 27, 9] (by decide))
  · exact (up h 25 [26, 27, 89] (by decide))
  · exact (up h 25 [26, 29, 17] (by decide))
  · exact (up h 25 [26, 29, 9] (by decide))
  · exact (up h 25 [26, 29, 89] (by decide))
  · exact (up h 25 [26, 17, 9] (by decide))
  · exact (up h 25 [26, 17, 89] (by decide))
  · exact (up h 25 [26, 9, 89] (by decide))
  · exact (up h 25 [27, 29, 17] (by decide))
  · exact (up h 25 [27, 29, 9] (by decide))
  · exact (up h 25 [27, 29, 89] (by decide))
  · exact (up h 25 [27, 17, 9] (by decide))
  · exact (up h 25 [27, 17, 89] (by decide))
  · exact (up h 25 [27, 9, 89] (by decide))
  · exact (up h 25 [29, 17, 9] (by decide))
  · exact (up h 25 [29, 17, 89] (by decide))
  · exact (up h 25 [29, 9, 89] (by decide))
  · exact (low h 25 [27, 29, 17, 9, 57, 89] (by decide))
  · exact (low h 25 [26, 29, 17, 9, 57, 89] (by decide))
  · exact (low h 25 [26, 27, 17, 9, 57, 89] (by decide))
  · exact (bitC h 24 0 0 (by decide))
  · exact (bitC h 24 0 1 (by decide))
  · exact (bitC h 24 0 2 (by decide))
  · exact (bitC h 24 0 3 (by decide))
  · exact (bitC h 24 0 4 (by decide))
  · exact (bitC h 24 0 5 (by decide))
  · exact (up h 26 [25, 28, 30] (by decide))
def R00704Words : List Nat := [0x1c80d4066025, 0x1c80d4066015, 0x3a80e406a033, 0x5a80e406a033, 0x1e80d4066025, 0x1e80d4066015, 0x3a80f406a033, 0x5a80f406a033, 0x1a80cc04a015, 0x3a80d4066025, 0x5a80d4066025, 0x3a80d4066015, 0x5a80d4066015, 0x5a81d406a033, 0x1e80e406a025, 0x1e80e406a015, 0x3a80f4072035, 0x5a80f4072035, 0x1c80d404a015, 0x3a80e406a025, 0x5a80e406a025, 0x3a80e406a015, 0x5a80e406a015, 0x5a81d4072035, 0x1e80d404a015, 0x3a80f406a025, 0x5a80f406a025, 0x3a80f406a015, 0x5a80f406a015, 0x5a81d407a035, 0x3a80d404a015, 0x5a80d404a015]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00704Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00704Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00704Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 26 [25, 28, 18] (by decide))
  · exact (up h 26 [25, 28, 10] (by decide))
  · exact (up h 26 [25, 28, 58] (by decide))
  · exact (up h 26 [25, 28, 90] (by decide))
  · exact (up h 26 [25, 30, 18] (by decide))
  · exact (up h 26 [25, 30, 10] (by decide))
  · exact (up h 26 [25, 30, 58] (by decide))
  · exact (up h 26 [25, 30, 90] (by decide))
  · exact (up h 26 [25, 18, 10] (by decide))
  · exact (up h 26 [25, 18, 58] (by decide))
  · exact (up h 26 [25, 18, 90] (by decide))
  · exact (up h 26 [25, 10, 58] (by decide))
  · exact (up h 26 [25, 10, 90] (by decide))
  · exact (up h 26 [25, 58, 90] (by decide))
  · exact (up h 26 [28, 30, 18] (by decide))
  · exact (up h 26 [28, 30, 10] (by decide))
  · exact (up h 26 [28, 30, 58] (by decide))
  · exact (up h 26 [28, 30, 90] (by decide))
  · exact (up h 26 [28, 18, 10] (by decide))
  · exact (up h 26 [28, 18, 58] (by decide))
  · exact (up h 26 [28, 18, 90] (by decide))
  · exact (up h 26 [28, 10, 58] (by decide))
  · exact (up h 26 [28, 10, 90] (by decide))
  · exact (up h 26 [28, 58, 90] (by decide))
  · exact (up h 26 [30, 18, 10] (by decide))
  · exact (up h 26 [30, 18, 58] (by decide))
  · exact (up h 26 [30, 18, 90] (by decide))
  · exact (up h 26 [30, 10, 58] (by decide))
  · exact (up h 26 [30, 10, 90] (by decide))
  · exact (up h 26 [30, 58, 90] (by decide))
  · exact (up h 26 [18, 10, 58] (by decide))
  · exact (up h 26 [18, 10, 90] (by decide))
def R00736Words : List Nat := [0x5a81d406a025, 0x5a81d406a015, 0x2d00e803c01c00d4048014, 0x2d00e803c01a80c8048014, 0x2d00e803801a80c8048014, 0x2d00e803c01c00d4064014, 0x2d00e803c01c00d4064024, 0x2d007803801a80c8048014, 0x1d007803801a80c8048014, 0x1f80e406e033, 0x1c80dc066027, 0x1c80dc066017, 0x3b80e406e033, 0x5b80e406e033, 0x1f80e406e027, 0x1f80e406e017, 0x5b80fc072037, 0x1c80dc04e017, 0x3b80e406e027, 0x5b80e406e027, 0x3b80e406e017, 0x5b80e406e017, 0x5b81dc072037, 0x1f80dc066027, 0x1f80dc066017, 0x3b80fc06e033, 0x5b80fc06e033, 0x1b80cc04e017, 0x3b80dc066027, 0x5b80dc066027, 0x3b80dc066017, 0x5b80dc066017]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem R00736Proof {p : Wedge.Path} {d t : List Nat} (h : Q7.OrbitH7.Physical d t p) :
    ∀ w ∈ R00736Words, Q7Rup.Sat (ext p d) (Q7Rup.val w) := by
  intro w hw
  simp only [R00736Words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (up h 26 [18, 58, 90] (by decide))
  · exact (up h 26 [10, 58, 90] (by decide))
  · exact (low h 26 [28, 30, 18, 10, 58, 90] (by decide))
  · exact (low h 26 [25, 30, 18, 10, 58, 90] (by decide))
  · exact (low h 26 [25, 28, 18, 10, 58, 90] (by decide))
  · exact (low h 26 [25, 28, 30, 10, 58, 90] (by decide))
  · exact (low h 26 [25, 28, 30, 18, 58, 90] (by decide))
  · exact (low h 26 [25, 28, 30, 18, 10, 90] (by decide))
  · exact (low h 26 [25, 28, 30, 18, 10, 58] (by decide))
  · exact (up h 27 [28, 25, 31] (by decide))
  · exact (up h 27 [28, 25, 19] (by decide))
  · exact (up h 27 [28, 25, 11] (by decide))
  · exact (up h 27 [28, 25, 59] (by decide))
  · exact (up h 27 [28, 25, 91] (by decide))
  · exact (up h 27 [28, 31, 19] (by decide))
  · exact (up h 27 [28, 31, 11] (by decide))
  · exact (up h 27 [28, 31, 91] (by decide))
  · exact (up h 27 [28, 19, 11] (by decide))
  · exact (up h 27 [28, 19, 59] (by decide))
  · exact (up h 27 [28, 19, 91] (by decide))
  · exact (up h 27 [28, 11, 59] (by decide))
  · exact (up h 27 [28, 11, 91] (by decide))
  · exact (up h 27 [28, 59, 91] (by decide))
  · exact (up h 27 [25, 31, 19] (by decide))
  · exact (up h 27 [25, 31, 11] (by decide))
  · exact (up h 27 [25, 31, 59] (by decide))
  · exact (up h 27 [25, 31, 91] (by decide))
  · exact (up h 27 [25, 19, 11] (by decide))
  · exact (up h 27 [25, 19, 59] (by decide))
  · exact (up h 27 [25, 19, 91] (by decide))
  · exact (up h 27 [25, 11, 59] (by decide))
  · exact (up h 27 [25, 11, 91] (by decide))
end TripleARoot

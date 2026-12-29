import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6OutRefBank : ∃ b : Nat → Nat, b=(fun i : Nat => let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x4e20e7c05c80b500e20f1409e839100c611f41a3804b01860264078808f0056008401c8089011a06c407d802f01020f7c02e807b15b6008c1bd8313002609dc1ae8043010604641278437010e0db405f830b015e019c24d8245037207bc06b84cd08821214071848308b20a8423f80cf0746093424a80a9 else (if page < 2 then 0x27601dc12b8255048e08d4102824302b60d4c019800b16160c9c04e8359033e063c18e80ab001e016c10381a900a6018407580e500ae000c059818900de0c6c0348011003a08fc048804d01b204140e2814b062e033400d814108de051c07f81d30386016418080a108660ff400f8065015a029411c810d else 0x536041c118838f01de0bac12580db02ae10240b5820900fa011413780bb02ce08cc09182ad006e13241e1848100020014006841b05460fa40708357000e00c403f812f08a60ad41a880f700da0c340208009013602dc153827d030a0cb402781a308e2084402a8019007e0a5c0b08049084e022c13f81bd)) else (if page < 4 then 0xfde009c566805f06ce0efc0c181ab03f600b406080a304b60bf410c818101a6103404b8413026203140a68051028a10c4216821d012605bc090844f00ea0c4400a80470872118c207803d078e1094014848d098603441a483af037602f404f82130332040c155836306fe0bdc120825d010a03f401a82d1 else (if page < 5 then 0x562054c16482a9086a08ec1ad832b091203541fc846b01ba043c09280cb070a10440d0811101ce092409481af01be04fc0798101012a06342238491091e09440538253085e00ec063819b052a05fc251802502c6129425e815f057e11541628283082a08dc03c822f002e10a40bc80f9076a01cc0c8806b else 0x5884ad07ee07041a5835f)))
  (v >>> (15*(i%64))) &&& 32767) := ⟨_,rfl⟩
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<7849, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) i : Nat).testBit k ∧ f (k/2)=(k%2==0)) → ∀ i<326, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (7849+i) : Nat).testBit k ∧ f (k/2)=(k%2==0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<14943, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6ProjectedBank) i : Nat).testBit k ∧ f (k/2)=(k%2==0)) → (∀ i<8175, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) i : Nat).testBit k ∧ f (k/2)=(k%2==0)) → ∀ i<16337, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1.c6MidBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 f ho hp
  have hn := h1 f hp
  apply h2 f ho
  intro i hi
  by_cases e : i < 7849
  · exact hp i e
  · have hh := hn (i-7849) (by omega)
    rw [show 7849+(i-7849)=i by omega] at hh
    exact hh
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6OutRefBank : ∃ b : Nat → Nat, b=(fun i : Nat => let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0xe4a10141d3813d05e60bd403681f308ca018c1c183e703060ddc21f8399073606040448109054209fc03c80110b4a00c401682eb017200fc0f58175046a1e04071804d044a05644938eff011612d425f8151058203b408783dd063611441d78255005e007c1be826d045e0064138871f013a0264151801d else 0x70e0aa4010823900260de4134826f03f6103c067824b03ca041441e80d302ce038406680c302960dec4ea8085014e068401b80f500c2010402b80ef04b60f8405084810e4e01a405e80770b3600ec019802b01ae01bc093803d0252047402f824d011a050c07c834500e2017404b8169019201241f285a3) else (if page < 3 then 0x8420bc4000800d00f600a40cf8075015e071c02d800f00d6020402880db031e009c0658227015600240ab82d702ba005c259834b01460a14052844b078e0874403835301820a2c04a841700aa051406e80930e36001c0c8817d047610f449582ed017e031c40e800504e6005401a800304ce0bec0e7848f else (if page < 4 then 0x4ba046c04f81cb050609e422780871dc6107400d8043135e28bc6d281c104d601cc0f78397024205fc08b80bb0016070c07b80d908620854229871d023203c4492875b004a05c404181e9018a01f4165805901f60a6c13e8115038a094c05980e7041e019c19280230eb2044405a82d907b6011415a8243 else 0xe410882ab01d203ac4bd80df011e026c38c80b1075a040c056809102aa03440d482a5173e054c0b78259)))
  (v >>> (15*(i%64))) &&& 32767) := ⟨_,rfl⟩
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<7145, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) i : Nat).testBit k ∧ f (k/2)=(k%2==0)) → ∀ i<279, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (7145+i) : Nat).testBit k ∧ f (k/2)=(k%2==0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<14943, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6ProjectedBank) i : Nat).testBit k ∧ f (k/2)=(k%2==0)) → (∀ i<7424, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) i : Nat).testBit k ∧ f (k/2)=(k%2==0)) → ∀ i<16337, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1.c6MidBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 f ho hp
  have hn := h1 f hp
  apply h2 f ho
  intro i hi
  by_cases e : i < 7145
  · exact hp i e
  · have hh := hn (i-7145) (by omega)
    rw [show 7145+(i-7145)=i by omega] at hh
    exact hh
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

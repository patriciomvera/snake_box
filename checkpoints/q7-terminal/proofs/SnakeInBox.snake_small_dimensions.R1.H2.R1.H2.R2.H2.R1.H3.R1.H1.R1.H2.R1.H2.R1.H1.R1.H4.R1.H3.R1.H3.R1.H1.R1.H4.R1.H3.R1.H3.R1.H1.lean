import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
import Mathlib
namespace Wedge
def adjacent (p x: Nat): Bool:= [1,2,4,8,16,32].contains (p ^^^ x)
def odd6 (x: Nat): Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)

abbrev Word (n : Nat) := Fin n → Bool
def FlipAt {n : Nat} (x y : Word n) (i : Fin n) : Prop :=
  x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
def wordAdj {n : Nat} (x y : Word n) : Prop := ∃ i, FlipAt x y i
def singleFlip (n x y : Nat) := (List.range n).any (fun i => x ^^^ (1 <<< i) == y)

def pack {n : Nat} (w : Word n) : Nat := (BitVec.ofBoolListLE (List.ofFn w)).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt {n : Nat} (w : Word n) : pack w < 2^n := by
  simpa only [pack,List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn w)).isLt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_bit {n : Nat} (w : Word n) (i : Fin n) : (pack w).testBit i.val = w i := by
  change (BitVec.ofBoolListLE (List.ofFn w)).getLsbD i.val = w i
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getD_getElem?]
  rw [dif_pos (by simp [i.isLt]),List.getElem_ofFn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective {n : Nat} : Function.Injective (@pack n) := by
  intro a b he
  funext i
  rw [←pack_bit a i,←pack_bit b i,he]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip_pack {n : Nat} {a b : Word n} {i : Fin n} :
    FlipAt a b i ↔ pack a ^^^ 2^i.val = pack b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases hk : k < n
    · let j : Fin n := ⟨k,hk⟩
      change ((pack a).testBit j.val ^^ decide (i.val=j.val)) = (pack b).testBit j.val
      rw [pack_bit a j,pack_bit b j]
      by_cases eq : i.val=j.val
      · have eql : i=j := Fin.ext eq
        subst j
        have ne := h.1
        cases ha : a i <;> cases hb : b i <;> simp_all
      · have ne : j≠i := fun e => eq (congrArg Fin.val e).symm
        simp [eq,h.2 j ne]
    · have le : 2^n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      have ha := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt a) le)
      have hb := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt b) le)
      have ne : i.val ≠ k := by have h := i.isLt; omega
      simp [ha,hb,ne]
  · intro he
    constructor
    · have e := congrArg (fun v : Nat => v.testBit i.val) he
      simp only [Nat.testBit_xor,Nat.testBit_two_pow,decide_true,pack_bit] at e
      intro same
      rw [same] at e
      cases b i <;> simp_all
    · intro j neq
      have ne : i.val≠j.val := fun h => neq (Fin.ext h.symm)
      have e := congrArg (fun v : Nat => v.testBit j.val) he
      simpa only [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false ne,Bool.xor_false,pack_bit] using e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem packAdj {n : Nat} (a b : Word n) :
    singleFlip n (pack a) (pack b) = true ↔ wordAdj a b := by
  rw [singleFlip,List.any_eq_true]
  constructor
  · rintro ⟨j,mem,e⟩
    have h := List.mem_range.mp mem
    refine ⟨⟨j,h⟩,flip_pack.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp e
  · rintro ⟨i,h⟩
    refine ⟨i.val,List.mem_range.mpr i.isLt,beq_iff_eq.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using flip_pack.mp h



abbrev Path := Fin 52 → Bool × Word 6
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧
  ∀ i j, (((p i).1 = (p j).1 ∧ wordAdj (p i).2 (p j).2) ∨
    ((p i).1 ≠ (p j).1 ∧ (p i).2 = (p j).2)) ↔ i.val+1=j.val ∨ j.val+1=i.val

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Word 6) : adjacent (pack x) (pack y) ↔ wordAdj x y := by
  rw [← packAdj, adjacent, List.contains_iff_mem, singleFlip, List.any_eq_true]
  have h : [1,2,4,8,16,32] = (List.range 6).map (fun i => 1 <<< i : Nat → Nat) := by decide
  rw [h,List.mem_map]
  apply exists_congr
  intro i
  rw [beq_iff_eq]
  constructor
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [← e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩


def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1


def changes : Bool → List Bool → Nat
  | _, [] => 0
  | s, t :: xs => (if s = t then 0 else 1) + changes t xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

def bit (x : Nat) := if odd6 x then 1 else 0
def tailSides (p : Path) (i : Fin 52) (n : Nat) (h : i.val+n=51) :=
  List.ofFn fun j : Fin n => (p ⟨i.val+j.val+1,by omega⟩).1
def Starts (p : Path) (x : Nat) (u : Nat) :=
  ∃ i j : Fin 52, u ≤ i.val ∧ i.val+1=j.val ∧ col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := by
  by_cases h : (p i).1 = (p j).1
  · exact .inl (g.1 (Prod.ext h (pack_injective eq)))
  exact .inr ((g.2 i j).mp (.inr ⟨h,pack_injective eq⟩))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projectAux (p : Path) (g : Good p) (n : Nat) (i : Fin 52) (h : i.val+n=51) :
    ∃ w d : List Nat, w.Nodup ∧ d.Nodup ∧
      (∀ x, x ∈ w ↔ ∃ j : Fin 52, i.val ≤ j.val ∧ col p j = x) ∧
      (∀ x, x ∈ d ↔ Starts p x i.val) ∧
      d.length = changes (p i).1 (tailSides p i n h) ∧
      w.length + d.length = n+1 ∧
      2*w.countP odd6 + 1 = w.length + bit (col p i) + bit (col p 51) := by
  induction n generalizing i with
  | zero =>
    have e : i=51 := Fin.ext (by omega)
    subst i
    refine ⟨[col p 51],[],by simp,by simp,?_,?_,by simp [tailSides,changes],rfl,?_⟩
    · intro x
      simp only [List.mem_singleton]
      exact ⟨fun eq => ⟨51,Nat.le_refl _,eq.symm⟩,fun ⟨j,hj,c⟩ => c.symm.trans (congrArg (col p) (Fin.ext (by omega)))⟩
    · intro x
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨a,b,ha,hb,_⟩
      omega
    · simp [bit]; split <;> omega
  | succ n ih =>
    let j : Fin 52 := ⟨i.val+1,by omega⟩
    have ij : i.val+1=j.val := rfl
    have hj : j.val+n=51 := by omega
    obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := ih j hj
    have ts : tailSides p i (n+1) h = (p j).1 :: tailSides p j n hj := by
      unfold tailSides
      rw [List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext a
      exact congrArg (fun l => (p l).1) (Fin.ext (by simp; omega))
    rw [ts, changes]
    have sm (x) : Starts p x i.val ↔
        (col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1) ∨ Starts p x j.val := by
      constructor
      · rintro ⟨a,b,ha,hb,r⟩
        by_cases e : i=a
        · have f : j=b := Fin.ext (by omega)
          exact .inl (e.symm ▸ f.symm ▸ r)
        exact .inr ⟨a,b,by omega,hb,r⟩
      · rintro (r|⟨a,b,ha,hb,r⟩)
        · exact ⟨i,j,Nat.le_refl _,ij,r⟩
        exact ⟨a,b,by omega,hb,r⟩
    have wm (x) : (∃ a : Fin 52, i.val ≤ a.val ∧ col p a=x) ↔ x=col p i ∨ x ∈ w := by
      rw [mw]
      constructor
      · rintro ⟨a,ha,rfl⟩
        by_cases e : a=i
        · exact .inl (congrArg _ e)
        exact .inr ⟨a,by omega,rfl⟩
      · rintro (rfl|⟨a,ha,rfl⟩)
        · exact ⟨i,Nat.le_refl _,rfl⟩
        exact ⟨a,by omega,rfl⟩
    rcases (g.2 i j).mpr (.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have f := flip (col p i) (col p j) (pack_lt (p i).2) ((adj_pack _ _).mpr a)
      have ne : col p i ≠ col p j := by intro e; rw [e] at f; simp at f
      refine ⟨col p i :: w,d,List.nodup_cons.mpr ⟨?_,nw⟩,nd,fun x => List.mem_cons.trans (wm x).symm,?_,by simp [s,sz],by simp; omega,?_⟩
      · rw [mw]
        rintro ⟨b,hb,e⟩
        have := close g e
        exact ne (e.symm.trans (congrArg _ (Fin.ext (by omega))))
      · intro x
        simp [sm,s,md]
      · simp only [List.countP_cons,List.length_cons,bit] at bal ⊢
        cases u : odd6 (col p i) <;> cases v : odd6 (col p j) <;> simp [u,v] at f bal ⊢ <;> omega
    · have eq : col p i = col p j := congrArg pack a
      refine ⟨w,col p i :: d,nw,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_,by simp [s,sz,Nat.add_comm],by simp; omega,by rwa [eq]⟩
      · rw [md]
        rintro ⟨a,b,ha,hb,_,e,_⟩
        have := close g e
        omega
      · intro x
        rw [wm]
        exact ⟨Or.inr,fun z => z.elim (fun ex => (mw x).mpr ⟨j,Nat.le_refl _,eq.symm.trans ex.symm⟩) id⟩
      · intro x
        simp [sm,eq,s,md,eq_comm]

structure Sheet (p : Path) (k : Nat) (w d : List Nat) : Prop where
  good : Good p
  nd : w.Nodup
  distinct : d.Nodup
  seen : ∀ x, x ∈ w ↔ ∃ j, col p j = x
  ports : ∀ x, x ∈ d ↔ Double p x
  size : d.length = k
  area : w.length + k = 52
  balance : 2*w.countP odd6 + 1 = w.length + bit (col p 0) + bit (col p 51)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projection (p : Path) (ord : Good p) :
    ∃ w d, Sheet p (changes (p 0).1 (tailSides p 0 51 rfl)) w d := by
  obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := projectAux p ord 51 0 rfl
  refine ⟨w,d,ord,nw,nd,?_,?_,sz,by omega,bal⟩
  · simp [mw]
  · simp [md,Starts,Double]

variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.bound (h : Sheet p k w d) : ∀ x ∈ w, x < 64 := by
  intro x hx
  obtain ⟨i,rfl⟩ := (h.seen x).mp hx
  exact pack_lt _
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.degree (h : Sheet p k w d) (x : Nat) (hx : x ∈ d) :
    w.countP (adjacent x) ≤ 2 := by
  have dbl := (h.ports x).mp hx
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : w.filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.seen y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.good.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]


def cube := List.range 64
def emptyCols (w : List Nat) := cube.filter fun x => !w.contains x
def shade (b : Bool) (x : Nat) := odd6 x == b
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (subsetCount cube w f List.nodup_range)
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset (h.nd.sublist List.filter_sublist)
    intro x hx
    simp only [cube,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
    exact ⟨⟨h.bound x hx.1,hx.1⟩,hx.2⟩
  rwa [eq] at a

def cap (k : Nat) := (13+k)/2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.capacity (h : Sheet p k w d) :
    (emptyCols w).length = 12+k ∧
    ∀ b, (12+k)/2 ≤ (emptyCols w).countP (shade b) ∧
         (emptyCols w).countP (shade b) ≤ cap k := by
  have ar := h.area
  have a := h.split (fun _ => true)
  have t (l : List Nat) : l.countP (fun _ => true) = l.length := by
    induction l <;> simp_all only [List.countP_cons, List.length_cons, ↓reduceIte, List.countP_nil,List.length_nil]
  rw [t,t,t,show cube.length = 64 by rfl] at a
  have b := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at b
  have c := h.balance
  have e (x) : bit x ≤ 1 := by unfold bit; split <;> decide
  have e0 := e (col p 0)
  have e1 := e (col p 51)
  have comp (l : List Nat) : l.countP (shade false) + l.countP odd6 = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases hx : odd6 x <;> simp [shade,hx] at * <;> omega
  refine ⟨by omega,?_⟩
  intro z
  have := comp (emptyCols w)
  unfold cap
  cases z
  · omega
  · rw [show shade true = odd6 by funext x; simp [shade]]
    omega


def restore27 (z : Fin 52 → Bool × Fin 64) : Path :=
  fun i => ((z i).1,fun j => (z i).2.val.testBit j.val)
theorem back27 (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    col (restore27 z) i = (z i).2.val := by
  exact (show ∀ y : Fin 64, pack (fun j : Fin 6 => y.val.testBit j.val) = y.val by decide) (z i).2
end Wedge
namespace Q7.Orbit001247
def adjacent (x y : Nat) := [1,2,4,8,16,32].contains (x ^^^ y)
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧ col p i=x ∧ col p j=x ∧ (p i).1≠(p j).1
end Q7.Orbit001247
namespace Higher
open Q7.Orbit001247
structure Sheet (p : Path) (_ : Nat) (t d : List Nat) : Prop where
  holes : ((List.range 64).filter fun y => !t.contains y).length = 19
  seen : ∀ x, x ∈ t ↔ ∃ i, col p i=x
  ports : ∀ x, x ∈ d ↔ Double p x
theorem close {p : Path} (h : Good p) {i j} (e : col p i=col p j) :
    i=j ∨ i.val+1=j.val ∨ j.val+1=i.val := by
  by_cases b : (p i).1=(p j).1
  · exact .inl (h.1 (Prod.ext b (Fin.ext e)))
  exact .inr ((h.2 i j).mp (.inr ⟨b,Fin.ext e⟩))
namespace Slack
def side (b : Bool) := (List.range 64).filter (fun x => (x.testBit |> (List.range 6).countP) % 2 == b.toNat)
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
end Slack
end Higher
section
namespace Higher.Glued
open Q7.Orbit001247
set_option maxHeartbeats 5000000 in
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

set_option maxHeartbeats 5000000 in
def pos (i : Nat) := 2^(2*i)
set_option maxHeartbeats 5000000 in
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 5000000 in
abbrev Assignment := Nat → Bool
set_option maxHeartbeats 5000000 in
def slot (x s : Nat) := 1+x+64*s
set_option maxHeartbeats 5000000 in
def project (x : Nat) := (x-1)%64
set_option maxHeartbeats 5000000 in
def sheet (x : Nat) := (x-1)/64
set_option maxHeartbeats 5000000 in
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
set_option maxHeartbeats 5000000 in
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
set_option maxHeartbeats 5000000 in
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

set_option maxHeartbeats 5000000 in
def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 5000000 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 5000000 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 5000000 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 5000000 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 5000000 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

set_option maxHeartbeats 5000000 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 5000000 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 5000000 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

variable {p : Path}
set_option maxHeartbeats 5000000 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 5000000 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 5000000 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
open scoped Classical
set_option maxHeartbeats 5000000 in
noncomputable def assign (p : Path) (n : Nat) : Bool := decide (Seen p ((n-1)%64) ((n-1)/64))
set_option maxHeartbeats 5000000 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 5000000 in
theorem forest (h : Good p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li
set_option maxHeartbeats 5000000 in
theorem cycleC (m : Good p) (xs : List Nat) (h : cycleOK xs) : Valid (assign p) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest m xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
end Higher.Glued
end
section
namespace Higher.Glued
open  Q7.Orbit001247
variable {p : Path} {x : Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem edge (h : Good p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inj (h : Good p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))


open scoped Classical
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def rank (p : Path) (x : Nat) : Nat :=
  if h : ∃ i, idAt p i = x then (Classical.choose h).val else 0
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem rankAt (g : Good p) (i : Fin 52) : rank p (idAt p i) = i.val := by
  unfold rank
  have h : ∃ j, idAt p j = idAt p i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg Fin.val (inj g (Classical.choose_spec h))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def turn (x y z : Nat) := inside x ∧ inside y ∧ inside z ∧ near y x ∧ near y z ∧ x ≠ z
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x y z) : Decidable (turn x y z) := by unfold turn; infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem twoSteps (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    rank p x + 2 = rank p z ∨ rank p z + 2 = rank p x := by
  obtain ⟨bx,byy,bz,xy,yz,ne⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  obtain ⟨k,rfl⟩ := (hit bz).mp c
  rw [rankAt g,rankAt g]
  have sep : i ≠ k := fun e => ne (congrArg _ e)
  have u := (edge g j i).mp xy
  have v := (edge g j k).mp yz
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def phase (p : Path) (x : Nat) := decide (rank p x / 2 % 2 = 1)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem opposite (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    phase p x ≠ phase p z := by
  have := twoSteps g t a b c
  unfold phase
  simp only [ne_eq,decide_eq_decide]
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def extended (p : Path) (start n : Nat) :=
  if n ≤ start then assign p n else phase p (n-start)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem phaseC (g : Good p) (start : Nat) (bound : 128 ≤ start) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (extended p start)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [start+x,start+z]) := by
  let f := extended p start
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f extended; rw [if_pos (Nat.le_trans bv.2 bound)]
  have ext (v : Nat) (bv : inside v) : f (start+v) = phase p v := by
    unfold inside at bv; unfold f extended
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=start+x) (by simp) (negOk h)
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+x) (by simp) (posOk h)
          · exact anyOk (x:=start+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))
end Higher.Glued
end
section
namespace Higher.Glued
open Q7.Orbit001247
variable {p : Path} {x y z m i j : Nat}
def touches (x y : Nat) := inside x ∧ inside y ∧ near x y
theorem oneStep (g : Good p) (t : touches x y) (a : assign p x) (b : assign p y) :
    rank p x + 1 = rank p y ∨ rank p y + 1 = rank p x := by
  obtain ⟨bx,byy,xy⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  rw [rankAt g,rankAt g]
  exact (edge g i j).mp xy
def consecutive (m i j : Nat) := (i+1)%m=j ∨ (j+1)%m=i
def label (p : Path) (m x i : Nat) := assign p x = true ∧ rank p x % m = i
theorem neighborLabel (g : Good p) (t : touches x y)
    (a : label p m x i) (b : label p m y j) : consecutive m i j := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  rcases oneStep g t a b with e|e
  · left; rw [Nat.mod_add_mod,e]
  · right; rw [Nat.mod_add_mod,e]
theorem different (g : Good p) (t : turn x y z) (hm : m=3 ∨ m=5)
    (a : label p m x i) (b : assign p y) (c : label p m z i) : False := by
  have := twoSteps g t a.1 b c.1
  have u := a.2
  have v := c.2
  rcases hm with rfl|rfl <;> omega
variable (f : Assignment) (idx : Nat → Nat → Nat)
structure Labels (p : Path) (m : Nat) : Prop where
  phys : ∀ v, inside v → f v = assign p v
  spec : ∀ v, inside v → ∀ i, i < m → (f (idx v i) = true ↔ label p m v i)
theorem chooseC (h : Labels f idx p m) (hm : 0 < m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : i < m) (hj : j < m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : i < m) :
    Valid f (neg (idx x i) ||| (neg y ||| neg (idx z i))) := by
  by_cases a : f (idx x i)
  · apply right
    by_cases b : f y
    · rw [h.phys y t.2.1] at b
      exact right (negOk (fun c => different g t hm ((h.spec x t.1 i hi).mp a) b
        ((h.spec z t.2.2.1 i hi).mp c)))
    exact left (negOk b)
  exact left (negOk a)
end Higher.Glued
end
section
namespace Higher.Glued
open Q7.Orbit001247
open scoped Classical
variable {p : Path} {f : Assignment} {n : Nat}
def ind (n x i : Nat) := n + 128*i + x
noncomputable def fill (p : Path) (m n : Nat) (u : Nat) : Bool :=
  decide (label p m ((u-n-1)%128+1) ((u-n-1)/128))
noncomputable def extend (p : Path) (f : Assignment) (n u : Nat) :=
  if u ≤ n then f u else if u ≤ n+384 then fill p 3 n u else fill p 5 (n+384) u
theorem atInd (p : Path) (m n x i : Nat) (h : inside x) :
    fill p m n (ind n x i) = true ↔ label p m x i := by
  unfold inside at h
  unfold fill ind
  rw [decide_eq_true_eq,show (n+128*i+x-n-1)%128+1=x by omega,
      show (n+128*i+x-n-1)/128=i by omega]
theorem extendLabels (b : 128 ≤ n) (a : ∀ x, inside x → f x = assign p x) :
    (∀ u, u ≤ n → extend p f n u = f u) ∧
    Labels (extend p f n) (ind n) p 3 ∧ Labels (extend p f n) (ind (n+384)) p 5 := by
  have unchanged (u) (h : u ≤ n) : extend p f n u = f u := by simp [extend,h]
  have phys (v) (h : inside v) := (unchanged v (Nat.le_trans h.2 b)).trans (a v h)
  refine ⟨unchanged,⟨phys,?_⟩,⟨phys,?_⟩⟩
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_pos (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_neg (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
end Higher.Glued
end
section
namespace CertV
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end CertV

namespace CertV
open Q7.Orbit001247
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

abbrev columns := Higher.Slack.side
abbrev mult := Higher.Slack.mult ports
def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

end CertV

open Q7.Orbit001247
namespace Q7.VReach
open  CertV
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Higher.Sheet p 7 t d
  num : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  have a := h.num
  exact if_neg (Ne.symm a)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def endCol (p : Path) (s : Nat) := if s=0 then col p 0 else col p 51

open scoped Classical
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 256 then endCol p ((n-129)/64) = (n-129)%64
                else ∃ s i, s < 2 ∧ i < 6 ∧ digit (endCol p s) s i = n)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem atEnd {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (endpoint x s) = true ↔ endCol p s = x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),
    show (129+x+64*s-129)/64=s by omega,show (129+x+64*s-129)%64=x by omega]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem bits {x s i : Nat} (hx : x < 64) (hs : s < 2) (hi : i < 6)
    (a : assign p (endpoint x s) = true) : assign p (digit x s i) = true := by
  have lo : 256 < digit x s i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨s,i,hs,hi,by rw [(atEnd hx hs).mp a]⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
    (a : assign p (257+2*k) = true) (b : assign p (258+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨s,i,hs,hi,dx⟩ := a
  obtain ⟨u,j,hu,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : s = u ∧ i = j := by
    cases bx : (endCol p s).testBit i <;> cases byy : (endCol p u).testBit j <;>
      simp only [bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> omega
  rw [eq.1,eq.2] at dx
  omega

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

end Q7.VReach
end
section
namespace Q7.VReach
open  CertV Q7.Orbit001247
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))
end Q7.VReach
end
section
namespace Q7.VReach
open  CertV Q7.Orbit001247
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    assign p (endpoint (project x) (sheet x)) = true ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z
end Q7.VReach
end
section
namespace Higher.Glued.VCount
open Higher.Glued
open Q7.Orbit001247
set_option maxHeartbeats 2000000 in
def miss (w : List Nat) (x : Nat) := ((List.range x).filter fun y => !w.contains y).length
set_option maxHeartbeats 2000000 in
def hole (x : Nat) := 345+x
set_option maxHeartbeats 2000000 in
def threshold (x j : Nat) := 408+20*x+j
set_option maxHeartbeats 2000000 in
noncomputable def counter (w : List Nat) (f : Assignment) (n : Nat) : Bool :=
  if n ≤ 344 then f n else if n ≤ 408 then !(w.contains (n-345))
  else decide ((n-409)%20+1 ≤ miss w ((n-409)/20))
set_option maxHeartbeats 2000000 in
theorem step (w : List Nat) (x : Nat) :
    miss w (x+1) = miss w x + if x ∈ w then 0 else 1 := by
  unfold miss
  rw [List.range_succ,List.filter_append,List.length_append]
  by_cases hx : x ∈ w <;> simp [hx]
variable {f : Assignment} {w : List Nat}
set_option maxHeartbeats 2000000 in
structure Counts (f : Assignment) (w : List Nat) : Prop where
  empty : ∀ x, x<64 → (f (hole x) = true ↔ x ∉ w)
  value : ∀ x j, x≤64 → 1≤j → j≤20 → (f (threshold x j) = true ↔ j ≤ miss w x)
set_option maxHeartbeats 2000000 in
theorem counterOK (w : List Nat) (f : Assignment) : Counts (counter w f) w := by
  constructor
  · intro x hx
    rw [counter,if_neg (by unfold hole;omega),if_pos (by unfold hole;omega)]
    simp [hole]
  intro x j _ h l
  unfold counter threshold
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
      show (408+20*x+j-409)%20+1=j by omega,show (408+20*x+j-409)/20=x by omega]
set_option maxHeartbeats 2000000 in
theorem stayC (h : Counts f w) (x j : Nat) (hx : x < 64) (ok : 1≤j ∧ j≤20) :
    Valid f (neg (threshold x j) ||| pos (threshold (x+1) j)) := by
  by_cases b : f (threshold x j)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) ok.1 ok.2] at b
    rw [h.value _ _ (by omega) ok.1 ok.2]
    rw [step];omega
  exact left (negOk b)
set_option maxHeartbeats 2000000 in
theorem firstC (h : Counts f w) (x : Nat) (hx : x<64) :
    Valid f (neg (hole x) ||| pos (threshold (x+1) 1)) := by
  by_cases a : f (hole x)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) (by decide) (by decide),step,if_neg ((h.empty _ hx).mp a)]
    omega
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem incC (h : Counts f w) (x j : Nat) (ok : x<64 ∧ 2≤j ∧ j≤20) :
    Valid f (neg (hole x) ||| (neg (threshold x (j-1)) ||| pos (threshold (x+1) j))) := by
  by_cases a : f (hole x)
  · apply right
    by_cases b : f (threshold x (j-1))
    · apply right; apply posOk
      obtain ⟨hx,l,u⟩ := ok
      rw [h.value _ _ (by omega) (by omega) (by omega)] at b
      rw [h.value _ _ (by omega) (by omega) u,step,if_neg ((h.empty _ hx).mp a)]
      omega
    exact left (negOk b)
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem capC {p : Path} {d} (s : Sheet p 7 w d) (h : Counts f w) :
    Valid f (neg (threshold 64 20)) := by
  apply negOk
  rw [ne_eq,h.value _ _ (by decide) (by decide) (by decide)]
  have b : miss w 64 = 12+7 := s.holes
  omega
end Higher.Glued.VCount
end
section
namespace Q7.VReach
open Q7.Orbit001247 CertV
open scoped Classical
noncomputable def start (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else decide (n-281 ∈ d)
noncomputable def middle (p : Path) (d t : List Nat) (n : Nat) : Bool :=
  if n ≤ 1708 then Higher.Glued.VCount.counter t (start p d) n else Higher.Glued.phase p (n-1708)
noncomputable def total (t : List Nat) (p : Path) (d : List Nat) :=
  Higher.Glued.extend p (middle p d t) 1836
variable {p : Path} {d t : List Nat}
theorem small (n : Nat) (b : n ≤ 1708) :
    total t p d n = Higher.Glued.VCount.counter t (start p d) n := by
  unfold total Higher.Glued.extend
  rw [if_pos (by omega),middle,if_pos b]
theorem beforeF {x : Nat} (b : x ≤ 280) : total t p d x = assign p x := by
  rw [small _ (by omega),Higher.Glued.VCount.counter,if_pos (by omega),start,if_pos b]
theorem counters : Higher.Glued.VCount.Counts (total t p d) t := by
  constructor
  · intro x hx
    rw [small _ (by unfold Higher.Glued.VCount.hole;omega)]
    exact (Higher.Glued.VCount.counterOK _ _).empty _ hx
  intro x j hx hj jl
  rw [small _ (by unfold Higher.Glued.VCount.threshold;omega)]
  exact (Higher.Glued.VCount.counterOK _ _).value _ _ hx hj jl
theorem basePhysical (x : Nat) (b : Higher.Glued.inside x) : middle p d t x = Higher.Glued.assign p x := by
  unfold Higher.Glued.inside at b
  rw [middle,if_pos (by omega),Higher.Glued.VCount.counter,if_pos (by omega),start,if_pos (by omega)]
  unfold assign Higher.Glued.assign
  simp only [decide_eq_decide,if_pos b.2] <;> rfl
theorem labels : Higher.Glued.Labels (total t p d) (Higher.Glued.ind 1836) p 3 ∧
    Higher.Glued.Labels (total t p d) (Higher.Glued.ind 2220) p 5 :=
  (Higher.Glued.extendLabels (n:=1836) (by decide) (basePhysical (p:=p) (d:=d) (t:=t))).2
end Q7.VReach
end
section
namespace Q7.VReach
open Q7.Orbit001247 CertV
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def D (x : Nat) := 281+x
set_option maxHeartbeats 3000000 in
theorem delta (x : Nat) (b : x<64) : total t p d (D x) = true ↔ x ∈ d := by
  rw [small _ (by unfold D;omega),Higher.Glued.VCount.counter,if_pos (by unfold D;omega),start,
      if_neg (by unfold D;omega),decide_eq_true_eq]
  simp [D]
include h
set_option maxHeartbeats 3000000 in
theorem portPin (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (total t p d) (pos (slot x s)) := by
  obtain ⟨i,_,_,l,_⟩ := (h.sh.ports x).mp a
  have b : x < 64 := l ▸ col_lt p i
  apply posOk
  rw [beforeF (by unfold slot;omega),cell b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.sh.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
set_option maxHeartbeats 3000000 in
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (total t p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : total t p d (D x)
  · exact right (portPin h x s ((delta _ ok.1).mp a) ok.2)
  exact left (negOk a)
set_option maxHeartbeats 3000000 in
theorem absent (x : Nat) (b : x<64) (no : x ∉ d) :
    Valid (total t p d) (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : total t p d (slot x 0)
  · apply right;apply negOk;intro u
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at a
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.sh.ports x).mpr
    rcases Higher.close h.ord (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
end Q7.VReach
end
section
namespace Q7.VReach
open CertV Q7.Orbit001247
variable {p : Path} {d t : List Nat} (h : Physical d t p)

variable (ext : Path → List Nat → Nat → Bool) (before : ∀ {d : List Nat} {x : Nat}, x ≤ 280 → ext p d x = assign p x)
include before
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      pos (endpoint (project x) (sheet x))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with z|⟨y,hy,r⟩
    · apply right
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)
end Q7.VReach
end
section
namespace Higher.Glued
open Q7.Orbit001247
open Q7.VReach (middle basePhysical)
variable {p : Path}
theorem phaseV (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (Q7.VReach.total t0 p d)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [1708+x,1708+z]) := by
  let f := Q7.VReach.total t0 p d
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f Q7.VReach.total extend
    rw [if_pos (by unfold inside at bv;omega)]
    exact basePhysical _ bv
  have ext (v : Nat) (bv : inside v) : f (1708+v) = phase p v := by
    unfold inside at bv
    unfold f Q7.VReach.total extend
    rw [if_pos (by omega),middle,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (1708+x)
          · exact anyOk (x:=1708+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=1708+x) (by simp) (negOk h)
        · by_cases h : f (1708+x)
          · exact anyOk (x:=1708+x) (by simp) (posOk h)
          · exact anyOk (x:=1708+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))
end Higher.Glued
end
section
namespace Q7.VReach
open Q7.Orbit001247 CertV
variable {p : Path} {d t : List Nat} (h : Physical d t p)
include h in
theorem mustExit (S : Nat → Prop)
    (a : ∃ i, S (idAt p i)) (b : ∃ i, ¬ S (idAt p i)) :
    ∃ i j, S (idAt p i) ∧ ¬ S (idAt p j) ∧ near (idAt p i) (idAt p j) := by
  apply Classical.byContradiction
  intro no
  have same (i j : Fin 52) (e : i.val + 1 = j.val) : S (idAt p i) ↔ S (idAt p j) := by
    constructor
    · intro mem
      exact Classical.byContradiction fun n => no ⟨i,j,mem,n,(edge h _ _).mpr (.inl e)⟩
    · intro mem
      exact Classical.byContradiction fun n => no ⟨j,i,mem,n,(edge h _ _).mpr (.inr e)⟩
  have flat (n : Nat) (l : n < 52) : S (idAt p 0) ↔ S (idAt p ⟨n,l⟩) := by
    induction n with
    | zero => exact Iff.rfl
    | succ n ih => exact (ih (by omega)).trans (same ⟨n,by omega⟩ _ rfl)
  obtain ⟨i,si⟩ := a
  obtain ⟨j,sj⟩ := b
  exact sj ((flat j.val j.isLt).mp ((flat i.val i.isLt).mpr si))
include h in
theorem leavePort (x : Nat) (a : x ∈ d) (ys : List Nat)
    (cover : ∀ v : Fin 128, project (v.val+1) ≠ x →
      (near (slot x 0) (v.val+1) ∨ near (slot x 1) (v.val+1)) → v.val+1 ∈ ys) :
    Valid (total t p d) (lits pos ys) := by
  have z : ∃ i, project (idAt p i) = x := by
    obtain ⟨i,_,_,e,_⟩ := (h.sh.ports x).mp a
    exact ⟨i,(proj p i).trans e⟩
  have out : ∃ i, project (idAt p i) ≠ x := by
    by_cases eq : x = 0
    · obtain ⟨i,_,_,e,_⟩ := (h.sh.ports 48).mp (h.sub (by decide))
      exact ⟨i,by rw [proj,e,eq]; decide⟩
    obtain ⟨i,_,_,e,_⟩ := (h.sh.ports 0).mp (h.sub (by decide))
    exact ⟨i,by rw [proj,e];exact Ne.symm eq⟩
  obtain ⟨i,j,u,v,b⟩ := mustExit h (fun y => project y = x) z out
  have l := bounds p j
  unfold inside at l
  have e : idAt p i = slot x (sheet (idAt p i)) := by rw [←u,inv (bounds _ _)]
  rw [e] at b
  have w := layer_lt p i
  rw [←side] at w
  have mem : idAt p j ∈ ys := by
    have q := cover ⟨idAt p j - 1,by omega⟩
    simp only [Nat.sub_add_cancel l.1] at q
    apply q v
    rcases (show sheet (idAt p i) = 0 ∨ sheet (idAt p i) = 1 by omega) with c|c
    · exact .inl (by rw [←c];exact b)
    exact .inr (by rw [←c];exact b)
  apply anyOk (g:=pos) mem
  apply posOk
  rw [beforeF (by omega)]
  exact (hit (bounds _ _)).mpr ⟨j,rfl⟩
end Q7.VReach
end
section
namespace Q7.VReach
open Q7.Orbit001247 CertV Higher
variable {p : Path}
set_option maxHeartbeats 5000000 in
def N0 : List Nat := [1,2,4,8,16,32]
set_option maxHeartbeats 5000000 in
def oriented (p : Path) :=
  ∀ x ∈ N0, Seen p x 1 → ∃ y ∈ N0, y < x ∧ Seen p y 0
set_option maxHeartbeats 5000000 in
theorem orientC (o : oriented p) (x : Nat) (xs : List Nat)
    (ok : x ∈ N0 ∧ x < 64 ∧ ∀ y ∈ N0, y < x → y ∈ xs) :
    Valid (total t p d) (neg (slot x 1) ||| lits (fun z => pos (slot z 0)) xs) := by
  by_cases a : total t p d (slot x 1)
  · apply right
    rw [beforeF (by unfold slot;omega),cell ok.2.1 (by decide)] at a
    obtain ⟨y,m,b,c⟩ := o _ ok.1 a
    apply anyOk (g:=fun z => pos (slot z 0)) (ok.2.2 y m b)
    apply posOk
    rw [beforeF (by unfold slot;omega),cell (by omega) (by decide)]
    exact c
  exact left (negOk a)
end Q7.VReach
end
section
namespace Q7.VReach
open CertV Q7.Orbit001247
variable {p : Path} {d t r : List Nat} {ps : List (Nat × Nat)}
set_option maxHeartbeats 3000000 in
def Fit (r : List Nat) (ps : List (Nat × Nat)) (d : List Nat) :=
  ∃ a ∈ ps, ∀ x, x ∈ d ↔ x ∈ r ++ [a.1,a.2]
set_option maxHeartbeats 3000000 in
theorem pc (fit : Fit r ps d) (xs ys : List Nat)
    (ok : ∀ a ∈ ps, (∃ x ∈ xs, x<64 ∧ x ∉ r++[a.1,a.2]) ∨
      (∃ y ∈ ys, y<64 ∧ y ∈ r++[a.1,a.2])) :
    Valid (total t p d) (lits (fun x => neg (D x)) xs ||| lits (fun x => pos (D x)) ys) := by
  obtain ⟨a,b,e⟩ := fit
  rcases ok a b with ⟨x,u,l,v⟩|⟨x,u,l,v⟩
  · apply left;apply anyOk (g:=fun x => neg (D x)) u
    exact negOk (fun h => v ((e x).mp ((delta x l).mp h)))
  apply right;apply anyOk (g:=fun x => pos (D x)) u
  exact posOk ((delta x l).mpr ((e x).mpr v))
variable (h : Physical d t p)
include h in
set_option maxHeartbeats 3000000 in
theorem bothC (x : Nat) (b : x<64) :
    Valid (total t p d) ((neg (slot x 0) ||| neg (slot x 1)) ||| pos (D x)) := by
  by_cases a : x ∈ d
  · exact right (posOk ((delta x b).mpr a))
  exact left (absent h x b a)
include h in
set_option maxHeartbeats 3000000 in
theorem missingC (x : Nat) (b : x<64) :
    Valid (total t p d) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (Higher.Glued.VCount.hole x)) := by
  by_cases hx : x ∈ t
  · apply left
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  exact right (posOk ((counters.empty _ b).mpr hx))
end Q7.VReach
end
namespace Wedge
theorem color27 {z : Fin 52 → Bool × Fin 64} {t d : List Nat}
    (h : Q7.VReach.Physical d t z) :
    (∀ b, (emptyCols t).countP (shade b) ≤ 10) ∧
    (emptyCols t).countP (shade (odd6 (z 0).2.val)) ≤ 9 := by
  obtain ⟨inj,adj⟩ := h.ord
  let p := restore27 z
  have pair (i j) : (p i).2=(p j).2 ↔ (z i).2=(z j).2 := by
    rw [← pack_injective.eq_iff]
    change col (restore27 z) i = col (restore27 z) j ↔ _
    rw [back27,back27,Fin.val_inj]
  have g : Good p := by
    constructor
    · intro i j e
      apply inj
      exact Prod.ext (show (p i).1 = (p j).1 from congrArg Prod.fst e) ((pair i j).mp (congrArg Prod.snd e))
    intro i j
    rw [← adj_pack,pair]
    change ((z i).1=(z j).1 ∧ adjacent (col (restore27 z) i) (col (restore27 z) j)) ∨ _ ↔ _
    rw [back27,back27]
    exact adj i j
  obtain ⟨w,v,sh⟩ := projection p g
  have he : emptyCols w = emptyCols t := by
    have eq : ∀ x, w.contains x = t.contains x := by
      intro x
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem,sh.seen,h.sh.seen,p,back27]
    unfold emptyCols
    simp only [eq]
  have hz : (emptyCols t).length = 19 := h.sh.holes
  have cap := sh.capacity
  rw [he,hz] at cap
  have ar := sh.area
  have b := sh.split odd6
  rw [he,show cube.countP odd6 = 32 by decide] at b
  have bal := sh.balance
  change 2*w.countP odd6+1 = w.length + bit (col (restore27 z) 0) + bit (col (restore27 z) 51) at bal
  rw [back27,back27] at bal
  constructor
  · intro c
    have le := (cap.2 c).2
    unfold Wedge.cap at le
    omega
  have comp (l : List Nat) : l.countP (shade false) + l.countP odd6 = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases hx : odd6 x <;> simp [shade,hx] at * <;> omega
  have := comp (emptyCols t)
  unfold bit at bal
  cases hx : odd6 (z 0).2.val
  · simp [hx] at bal
    split at bal <;> omega
  rw [show shade true = odd6 by funext i;simp [shade]]
  simp [hx] at bal
  split at bal <;> omega
end Wedge
namespace Q7.VReach
open CertV Q7.Orbit001247
open Wedge (cube shade emptyCols odd6)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
def bank (b : Bool) := cube.filter (shade b)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem banks (b) : (bank b).length = 32 := by cases b <;> decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
def holes (t : List Nat) (b : Bool) (i : Nat) :=
  ((bank b).take i).countP fun x => !t.contains x
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
def idx (b : Bool) (i j : Nat) := 2860 + b.toNat*352 + i*11 + j
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
noncomputable def plus (t : List Nat) (p : Path) (d : List Nat) (n : Nat) :=
  if n ≤ 2860 then total t p d n else
  decide ((n-2861)%11+1 ≤ holes t (decide (3212 < n)) ((n-2861)%352/11+1))
variable {t d : List Nat} {p : Path}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem carry {m} (h : Valid (total t p d) m) (bound : m < 2^5722) :
    Valid (plus t p d) m := by
  obtain ⟨k,u,v⟩ := h
  have le : k < 5722 := by
    apply Classical.byContradiction;intro z
    have l := Nat.pow_le_pow_right (by decide : 0<2) (show 5722 ≤ k by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound l)] at u
    contradiction
  exact ⟨k,u,by rw [plus,if_pos (by omega)]; exact v⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem val (b : Bool) (i j : Nat) (l : i<32) (a : 1 ≤ j) (e : j ≤ 11) :
    plus t p d (idx b i j) = true ↔ j ≤ holes t b (i+1) := by
  unfold plus
  rw [if_neg (by unfold idx;omega),decide_eq_true_eq]
  have z : decide (3212 < idx b i j) = b := by cases b <;> simp [idx] <;> omega
  rw [z]
  cases b <;> simp only [idx,Bool.toNat_false,Bool.toNat_true]
  · rw [show (2860+0*352+i*11+j-2861)%11+1=j by omega,
        show (2860+0*352+i*11+j-2861)%352/11=i by omega]
  rw [show (2860+1*352+i*11+j-2861)%11+1=j by omega,
      show (2860+1*352+i*11+j-2861)%352/11=i by omega]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem step (b : Bool) (i x : Nat) (l : i<32)
    (hx : (bank b)[i]? = some x) :
    holes t b (i+1) = holes t b i + if x ∈ t then 0 else 1 := by
  have lt : i < (bank b).length := by rw [banks];exact l
  have e : (bank b)[i]=x := by rw [List.getElem?_eq_getElem lt] at hx; exact Option.some.inj hx
  unfold holes
  rw [List.take_succ_eq_append_getElem lt,e,List.countP_append]
  by_cases m : x ∈ t <;> simp [m]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem monoC (b : Bool) (i j : Nat) (ok : 0 < i ∧ i<32 ∧ 1≤j ∧ j≤11) :
    Valid (plus t p d) (neg (idx b (i-1) j) ||| pos (idx b i j)) := by
  obtain ⟨a,l,r,s⟩ := ok
  by_cases m : plus t p d (idx b (i-1) j)
  · apply right;apply posOk
    rw [val b _ _ (by omega) r s,Nat.sub_add_cancel a] at m
    rw [val b _ _ l r s]
    have e : i < (bank b).length := by rw [banks];exact l
    have := step (t:=t) b i _ l (List.getElem?_eq_getElem e)
    omega
  exact left (negOk m)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
def inc (b : Bool) (i x j : Nat) :=
  neg (Higher.Glued.VCount.hole x) ||| ((if j=1 then 0 else neg (idx b (i-1) (j-1))) ||| pos (idx b i j))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem incC (b : Bool) (i x j : Nat)
    (ok : i<32 ∧ x<64 ∧ (bank b)[i]?=some x ∧ 1≤j ∧ j≤11 ∧ (j=1 ∨ i>0)) :
    Valid (plus t p d) (inc b i x j) := by
  obtain ⟨l,c,k,u,r,o⟩ := ok
  unfold inc
  by_cases a : plus t p d (Higher.Glued.VCount.hole x)
  · apply right
    rw [plus,if_pos (by unfold Higher.Glued.VCount.hole;omega),counters.empty _ c] at a
    by_cases g : j=1
    · apply right;apply posOk;rw [val b _ _ l u r,step b i x l k,if_neg a]; omega
    rw [if_neg g]
    by_cases t1 : plus t p d (idx b (i-1) (j-1))
    · apply right;apply posOk
      rw [val b _ _ (by omega) (by omega) (by omega),Nat.sub_add_cancel (by omega)] at t1
      rw [val b _ _ l u r,step b i x l k,if_neg a];omega
    exact left (negOk t1)
  exact left (negOk a)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem allH (b : Bool) : holes t b 32 = (emptyCols t).countP (shade b) := by
  unfold holes
  rw [List.take_of_length_le (by rw [banks])]
  simp only [bank,emptyCols,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm]
variable (h : Physical d t p)
include h in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem limitC (b : Bool) : Valid (plus t p d) (neg (idx b 31 11)) := by
  apply negOk;rw [ne_eq,val b _ _ (by decide) (by decide) (by decide),allH]
  exact Nat.not_le.mpr (Nat.lt_succ_of_le ((Wedge.color27 h).1 b))
include h in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem endC (x : Nat) (b : Bool) (ok : x<64 ∧ odd6 x = b) :
    Valid (plus t p d) (neg (endpoint x 0) ||| neg (idx b 31 10)) := by
  by_cases a : plus t p d (endpoint x 0)
  · apply right;apply negOk
    rw [plus,if_pos (by unfold endpoint;omega),beforeF (by unfold endpoint;omega),
      atEnd ok.1 (by decide)] at a
    change col p 0 = x at a
    rw [ne_eq,val b _ _ (by decide) (by decide) (by decide),allH]
    have bound := (Wedge.color27 h).2
    have okOdd : Wedge.odd6 (p 0).2.val = b := (congrArg Wedge.odd6 a).trans ok.2
    rw [okOdd] at bound
    omega
  exact left (negOk a)
end Q7.VReach
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact
namespace Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (leaf 4522433) (.fork (leaf 4440547) (leaf 4489617)))) (.fork (.fork (leaf 101716973625397) (.fork (leaf 138003676356763) (leaf 83022725570691))) (.fork (.fork (leaf 121506572230805) (leaf 4407807)) (.fork (leaf 70926889590849) (leaf 85214231748627))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16084282273381965851) (.fork (leaf 128108474212521) (leaf 56007327))) (.fork (leaf 136902151184565) (.fork (leaf 44562194537) (leaf 68723570810925)))) (.fork (.fork (leaf 442166977231) (.fork (leaf 56628540203047) (leaf 57842559))) (.fork (.fork (leaf 123709890961621) (leaf 62129454243881)) (.fork (leaf 55597677) (leaf 42548682827))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 7 14 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 713101823203087120943374598160) (.fork (leaf 1228109365533442170262822191216) (leaf 107211444477955))) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 16404059292234702979) (leaf 139104396091565)))) (.fork (.fork (leaf 86322065858587) (.fork (leaf 140200551768223) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 54516201) (leaf 4588023)) (.fork (leaf 138005018271867) (leaf 130303738617901))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51004375112) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))) (.fork (.fork (leaf 434381398715) (leaf 141304358904001)) (.fork (leaf 87421576536091) (leaf 59930162339885)))) (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 103915996946589))) (.fork (.fork (leaf 689) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 4588029))))) :=
  ⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54225993848) (.fork (leaf 55794309) (leaf 4407735))) (.fork (leaf 43219853397) (.fork (leaf 440421933773) (leaf 472101184289)))) (.fork (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 4473219) (leaf 34636831121435))) (.fork (.fork (leaf 4538825) (leaf 120409073868827)) (.fork (leaf 56728311) (leaf 46732801187861))))) :=
  ⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),⟨(incC true 6 13 3 (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (leaf 137997098901563) (.fork (leaf 1247920940039696207939779362936) (leaf 139105066770555)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 85222285795459) (leaf 452503003883))) (.fork (.fork (leaf 601) (leaf 123709890928797)) (.fork (leaf 109412615250051) (leaf 52828443))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(monoC true 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 467537224469) (leaf 85218258280467))) (.fork (leaf 67627146567755) (.fork (leaf 673) (leaf 69823350956079)))) (.fork (.fork (leaf 54139323) (.fork (leaf 1143928535577249675705230409806) (leaf 140204444672183))) (.fork (.fork (leaf 89618989211651) (leaf 4506029)) (.fork (leaf 96211495673899) (leaf 1005271996146404660473263865878))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 8 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 455724622579) (.fork (leaf 42817151055) (leaf 35737953542185))) (.fork (.fork (leaf 123710025097375) (leaf 4506097)) (.fork (leaf 470893077275) (leaf 67626072629275)))) (.fork (.fork (leaf 99509627953203) (.fork (leaf 107213323526147) (leaf 4243787))) (.fork (.fork (leaf 102815008776219) (leaf 141304358510783)) (.fork (leaf 4227393) (leaf 4563499))))) :=
  ⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54696447) (.fork (leaf 72020360486915) (leaf 4489723))) (.fork (leaf 51809779796) (.fork (leaf 4588005) (leaf 55450203)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 42145980485) (leaf 57285435))) (.fork (.fork (leaf 4407727) (leaf 141304224686273)) (.fork (leaf 16079800114231795843) (leaf 4456857))))) :=
  ⟨⟨⟨(monoC true 11 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56367819) (.fork (leaf 106115691307167) (leaf 124801751244899))) (.fork (leaf 54352341) (.fork (leaf 476933612333) (leaf 140204578889951)))) (.fork (.fork (leaf 70927023808577) (.fork (leaf 15976165094388424707) (leaf 128108608430249))) (.fork (.fork (leaf 106115288719541) (leaf 43756789853)) (.fork (leaf 67624059232283) (leaf 94018647187587))))) :=
  ⟨⟨⟨(monoC true 20 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 9 6 (by decide)),⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53926305) (.fork (leaf 139104664330421) (leaf 4571523))) (.fork (leaf 4440523) (.fork (leaf 4538779) (leaf 48453926946)))) (.fork (.fork (leaf 129207851573347) (.fork (leaf 990414902064831194602836918288) (leaf 450892194535))) (.fork (.fork (leaf 137996964618299) (leaf 4424185)) (.fork (leaf 1049843277505555235159850156072) (leaf 4571561))))) :=
  ⟨⟨⟨(monoC true 7 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105067229307) (.fork (leaf 4571585) (leaf 49796268086))) (.fork (.fork (leaf 4506083) (leaf 4538769)) (.fork (leaf 55220799) (leaf 134702591025205)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 1020129090227928585098253926428) (leaf 747749031476021552104815771662))) (.fork (.fork (leaf 70926889525313) (leaf 85216110829595)) (.fork (leaf 15940131898786537499) (leaf 136905372803241))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136901614280873) (.fork (leaf 139105067245789) (leaf 4587973))) (.fork (leaf 66527500754985) (.fork (leaf 55614063) (leaf 140202833862871)))) (.fork (.fork (leaf 53565813) (.fork (leaf 52232238784587) (leaf 4424177))) (.fork (.fork (leaf 57465681) (leaf 22541129293831)) (.fork (leaf 123709622493337) (leaf 107211712913411))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 5 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 1104319288916514748262704726078) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 54663675) (.fork (leaf 72022507954179) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 4243837) (leaf 51407077454)) (.fork (leaf 453979579121) (leaf 623))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 11 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53205321) (.fork (leaf 141304224751841) (leaf 62125695672361))) (.fork (leaf 16516610251866202171) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 42686259806) (leaf 70927023349823))) (.fork (.fork (leaf 444985893593) (leaf 100617059377319)) (.fork (leaf 58203051) (leaf 4391295))))) :=
  ⟨⟨⟨(monoC true 3 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473239) (.fork (leaf 457201197817) (leaf 4522423))) (.fork (.fork (leaf 55528894341157) (leaf 136905641205941)) (.fork (leaf 57662313) (leaf 575)))) (.fork (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 140203907735727) (leaf 4440475))) (.fork (.fork (leaf 464852542219) (leaf 99515801968661)) (.fork (leaf 48051224604) (leaf 54430859288579))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (.fork (leaf 137997233119323) (leaf 4243795))) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1049843277800734667185862017064) (leaf 140204578660475)))) (.fork (.fork (leaf 50601672770) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 139103322218653) (leaf 53008689)) (.fork (leaf 57105189) (leaf 131403384741935))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 2 1 (by decide))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358969569) (.fork (leaf 35737416622125) (leaf 85218258542619))) (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 138001260109979)))) (.fork (.fork (leaf 45636067449) (.fork (leaf 443643552467) (leaf 124805644050563))) (.fork (.fork (leaf 58022805) (leaf 127007083520135)) (.fork (leaf 53823291506) (leaf 69827109511271))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588017) (.fork (leaf 57613155) (leaf 136904298930329))) (.fork (leaf 4432411) (.fork (leaf 16228415060087103611) (leaf 120406926319643)))) (.fork (.fork (leaf 464449839883) (.fork (leaf 129207986053219) (leaf 137997098901619))) (.fork (.fork (leaf 72020360519683) (leaf 4588027)) (.fork (leaf 52212482138) (leaf 437334549187))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 141303956250817))) (.fork (.fork (leaf 76425118900227) (leaf 18143888236565)) (.fork (leaf 16516663028424859803) (leaf 138004481728715)))) (.fork (.fork (leaf 105015642808479) (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 58399683) (leaf 140204578824383)) (.fork (leaf 85214097530891) (leaf 16079734143533146123))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132506789388457) (.fork (leaf 458543538941) (leaf 136901614297269))) (.fork (leaf 655) (.fork (leaf 67623924883483) (leaf 53959077)))) (.fork (.fork (leaf 473577759523) (.fork (leaf 583) (leaf 101716972740661))) (.fork (.fork (leaf 56908557) (leaf 4424129)) (.fork (leaf 48856629288) (leaf 133605897822307))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩⟩,⟨⟨(incC true 28 56 8 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55073325) (.fork (leaf 935920755438411884356153589818) (leaf 4497955))) (.fork (leaf 58384761) (.fork (leaf 4555177) (leaf 140204713140347)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4555201) (leaf 4473315))) (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 105015105871919) (leaf 4432411))))) :=
  ⟨⟨⟨(monoC true 13 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 59 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85214231748619) (.fork (leaf 16079778123998781467) (leaf 458812007165))) (.fork (leaf 101716973658265) (.fork (leaf 665) (leaf 35738356211759)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 473846227747) (leaf 72022508199939))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424149)) (.fork (leaf 52883652708) (leaf 455456154355))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(incC true 18 37 8 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 635) (.fork (leaf 35737953558581) (leaf 68727329169461))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)) (.fork (leaf 123709622493385) (leaf 80823433846787)))) (.fork (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 16516663028425121947) (leaf 86322065793051))) (.fork (.fork (leaf 56531679) (leaf 792339658304644129070137081888)) (.fork (leaf 4424161) (leaf 54532587))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004481663099) (.fork (leaf 940910596906454227163330347068) (leaf 1119166712108040132263515553860))) (.fork (leaf 55401045) (.fork (leaf 615) (leaf 767577834835439090877182820374)))) (.fork (.fork (leaf 822053845287203943693542785036) (.fork (leaf 141304358772929) (leaf 35737416605737))) (.fork (.fork (leaf 102814739554331) (leaf 68726792233005)) (.fork (leaf 16516627844052246619) (leaf 1010224360840251973481320841240))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 15 4 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139100905971885) (.fork (leaf 124801482793059) (leaf 5014110))) (.fork (leaf 54303183) (.fork (leaf 4407759) (leaf 99517413531813)))) (.fork (.fork (leaf 58186665) (.fork (leaf 141304358985975) (leaf 54494462076))) (.fork (.fork (leaf 4407703) (leaf 457066963705)) (.fork (leaf 645) (leaf 29140078370853))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(monoC true 9 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 30 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 138005018599603) (leaf 57645927))) (.fork (leaf 68725718556749) (.fork (leaf 99509627953173) (leaf 4497955)))) (.fork (.fork (leaf 4587977) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 129208120270947)) (.fork (leaf 54876693) (leaf 137997233119347))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 140204578857083) (leaf 124808194449539))) (.fork (.fork (leaf 134705812644067) (leaf 98416693764227)) (.fork (leaf 55253571) (leaf 134702322458677)))) (.fork (.fork (leaf 57088803) (.fork (leaf 105015105675311) (leaf 4588031))) (.fork (.fork (leaf 85216110796811) (leaf 16408510665058967587)) (.fork (leaf 56171187) (leaf 45501833335))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 24 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 87420906365063) (.fork (leaf 443509318355) (leaf 58006419))) (.fork (leaf 107211175518211) (.fork (leaf 4440573) (leaf 4587989)))) (.fork (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 639) (leaf 140202833862815))) (.fork (.fork (leaf 4342049) (leaf 4530727)) (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),⟨(incC true 8 16 4 (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16480616639220310139) (.fork (leaf 4440557) (leaf 120407194820635))) (.fork (.fork (leaf 45631544647683) (leaf 4407743)) (.fork (leaf 46843117578) (leaf 4260161)))) (.fork (.fork (leaf 4588001) (.fork (leaf 58384685) (leaf 72022507970563))) (.fork (.fork (leaf 4522491) (leaf 1158785629363639204299945443412)) (.fork (leaf 4358525) (leaf 87421443301511))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 454248047345) (.fork (leaf 629) (leaf 4210999))) (.fork (leaf 67627683438675) (.fork (leaf 141304224555201) (leaf 4358529)))) (.fork (.fork (leaf 16228362279233740827) (.fork (leaf 138004616012003) (leaf 4473241))) (.fork (.fork (leaf 461765157637) (leaf 140200686117039)) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960))))) :=
  ⟨⟨⟨(incC true 15 31 7 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 445254361817) (.fork (leaf 4407799) (leaf 58383297))) (.fork (.fork (leaf 66526426882133) (leaf 85214231765019)) (.fork (leaf 15971660945005240323) (leaf 136905372803301)))) (.fork (.fork (leaf 55958169) (.fork (leaf 101717107974313) (leaf 653))) (.fork (.fork (leaf 67624193450011) (leaf 111610833232003)) (.fork (leaf 53942691) (leaf 99513654485013))))) :=
  ⟨⟨⟨(incC true 9 19 6 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 18 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 4571547) (leaf 56892171))) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 129207851311203) (leaf 55056939)))) (.fork (.fork (leaf 137996964552795) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 139105067163771) (leaf 4596271)) (.fork (leaf 4555235) (leaf 4571537))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452368769771) (.fork (leaf 91819355463811) (leaf 96218475782191))) (.fork (leaf 4210991) (.fork (leaf 85218258313243) (leaf 15935627749403353115)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 136901614280857))) (.fork (.fork (leaf 54122937) (leaf 140204444672231)) (.fork (leaf 473980461859) (leaf 74225826193411))))) :=
  ⟨⟨⟨(incC true 14 28 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 11 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 139105067180253) (leaf 455590388467))) (.fork (leaf 53582199) (.fork (leaf 4456945) (leaf 470758843163)))) (.fork (.fork (leaf 89620063739907) (.fork (leaf 69826438291503) (leaf 16476099295160590435))) (.fork (.fork (leaf 87421577486363) (leaf 125909315919971)) (.fork (leaf 46440415236) (leaf 792339655980340863884071403552))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨(monoC true 5 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522465) (.fork (leaf 54680061) (leaf 58384669))) (.fork (.fork (leaf 72018749874179) (leaf 4407803)) (.fork (leaf 4268551) (leaf 1119161876109595754168954421316)))) (.fork (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 41877512257))) (.fork (.fork (leaf 122606218076311) (leaf 57269049)) (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 11 4 (by decide)),(endC h 13 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4243739) (.fork (leaf 16512106102483017787) (leaf 56351433))) (.fork (leaf 54335955) (.fork (leaf 96218610196615) (leaf 476799378221)))) (.fork (.fork (leaf 141304358985919) (.fork (leaf 15976151900248694787) (leaf 136904835915977))) (.fork (.fork (leaf 4522391) (leaf 55827081)) (.fork (leaf 43488321625) (leaf 136905641074869))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩,⟨(monoC true 9 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 472369652513) (.fork (leaf 68725718491165) (leaf 38655893521))) (.fork (leaf 4538755) (.fork (leaf 52228882915351) (leaf 132507191861423)))) (.fork (.fork (leaf 4489627) (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718))) (.fork (.fork (leaf 54431396159491) (leaf 990414902064898750246649135120)) (.fork (leaf 55024167) (leaf 137997233119291))))) :=
  ⟨⟨⟨(incC true 27 55 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (leaf 117110136316053) (.fork (leaf 452771472107) (leaf 467805692693)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)) (.fork (leaf 460288582399) (leaf 681))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),⟨(incC true 14 28 7 (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 124805778268291) (leaf 475322802985))) (.fork (.fork (leaf 4522493) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283)))) (.fork (.fork (leaf 53746059) (.fork (leaf 138005152948451) (leaf 136903761928345))) (.fork (.fork (leaf 4440451) (leaf 4473289)) (.fork (leaf 16223910910703919227) (leaf 102814740209691))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 6 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56711925) (.fork (leaf 133606032564323) (leaf 137997098901611))) (.fork (leaf 58384695) (.fork (leaf 72022508003331) (leaf 1158778375661147563935220793428)))) (.fork (.fork (leaf 4440517) (.fork (leaf 66528037642343) (leaf 100615582834823))) (.fork (.fork (leaf 4243789) (leaf 1228113899115955196763739390064)) (.fork (leaf 141303956119745) (leaf 757673105447744466510940487698))))) :=
  ⟨⟨⟨(monoC true 22 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 26 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 80823165411331) (.fork (leaf 16512158879041675419) (leaf 138004481728683))) (.fork (leaf 4571545) (.fork (leaf 56498907) (leaf 124802288148579)))) (.fork (.fork (leaf 133) (.fork (leaf 54483429) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 478410187567) (leaf 131403384971311)) (.fork (leaf 140204578693311) (leaf 70926889590897))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85216110813211) (.fork (leaf 16084264681195659291) (leaf 136904835899593))) (.fork (leaf 55990941) (.fork (leaf 106115288703145) (leaf 44025258081)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 442032743119) (leaf 57826173))) (.fork (.fork (leaf 134702322065461) (leaf 4456897)) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 18 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),⟨(incC true 7 14 4 (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 451160662759) (.fork (leaf 139105066262651) (leaf 4522489))) (.fork (.fork (leaf 4456873) (leaf 58384765)) (.fork (leaf 70925010083873) (leaf 1228113899115955198964373520496)))) (.fork (.fork (leaf 470624609051) (.fork (leaf 136904298930389) (leaf 89619526868995))) (.fork (.fork (leaf 62129856700463) (leaf 16512158879041937563)) (.fork (leaf 817101480593356630685620125706) (leaf 139104127590573))))) :=
  ⟨⟨⟨(incC true 13 26 6 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 26 52 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 102814874558491) (.fork (leaf 4456929) (leaf 72020360470531))) (.fork (leaf 138004481400955) (.fork (leaf 51272843340) (leaf 4440549)))) (.fork (.fork (leaf 55417431) (.fork (leaf 69825364353055) (leaf 41743278143))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 1178595087880760525202285363292)) (.fork (leaf 53188935) (leaf 822053845287203942044074016780))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57252663) (.fork (leaf 141304224751857) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 120406925860891) (leaf 16512123694669062235)) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047)))) (.fork (.fork (leaf 124801751228515) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 141304358985967))))) :=
  ⟨⟨⟨(monoC true 25 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54628696190) (.fork (leaf 55810695) (leaf 4473271))) (.fork (leaf 440556167885) (.fork (leaf 29140078338053) (leaf 139104933028021)))) (.fork (.fork (leaf 472235418401) (.fork (leaf 4440499) (leaf 51132995575837))) (.fork (.fork (leaf 38521659407) (leaf 99513654517813)) (.fork (leaf 4505987) (leaf 133606166782051))))) :=
  ⟨⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),⟨(monoC true 17 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 6 13 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 27 55 9 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54893079) (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 4243797) (leaf 140204578791547)) (.fork (leaf 124808731320451) (leaf 50467438656)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 452637237995) (leaf 134702322327605))) (.fork (.fork (leaf 4972590) (leaf 467671458581)) (.fork (leaf 131404458745903) (leaf 141304358969585))))) :=
  ⟨⟨⟨(monoC true 12 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 26941189365801) (.fork (leaf 136905775325399) (leaf 16404006515675783203))) (.fork (leaf 460154348287) (.fork (leaf 138001528610971) (leaf 679)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 54155709) (leaf 4571565))) (.fork (.fork (leaf 4465183) (leaf 945862961526514563876414799934)) (.fork (leaf 118210990497927) (leaf 53689057392))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩⟩,⟨(incC true 19 38 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),⟨(monoC true 8 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 455858856691) (.fork (leaf 1084492905179650891422031331382) (leaf 66524816023605))) (.fork (leaf 4555249) (.fork (leaf 123709622395033) (leaf 4407683)))) (.fork (.fork (leaf 4342045) (.fork (leaf 16476112489837125755) (leaf 102814740275227))) (.fork (.fork (leaf 56695539) (leaf 127008962797667)) (.fork (leaf 54712833) (leaf 137997233135739))))) :=
  ⟨⟨⟨(incC true 16 32 8 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72019286777859) (.fork (leaf 4555259) (leaf 1158785629216065251710269030484))) (.fork (leaf 4391293) (.fork (leaf 100615985504407) (leaf 4440541)))) (.fork (.fork (leaf 53385567) (.fork (leaf 67627683438643) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 141303956250849) (leaf 16223858129850556443)) (.fork (leaf 138004750229731) (leaf 4522393))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 4 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140200686117023) (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 478275953455) (leaf 70927023743041)) (.fork (leaf 85214097530899) (leaf 16084238292916330507)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 55974555) (leaf 101717107974297))) (.fork (.fork (leaf 43891023967) (leaf 67623924949019)) (.fork (leaf 441898509007) (leaf 1238016210762704572061983604852))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57809787) (.fork (leaf 39058595863) (leaf 762606125262424593148619816980))) (.fork (leaf 140203773255855) (.fork (leaf 1109252612881106658073752371264) (leaf 133605898084451)))) (.fork (.fork (leaf 990405230067978467210733617168) (.fork (leaf 451026428647) (leaf 137996964552763))) (.fork (.fork (leaf 4473337) (leaf 1049828770395719859609753681960)) (.fork (leaf 58384753) (leaf 139105067032699))))) :=
  ⟨⟨⟨(monoC true 28 8 (by decide)),⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),⟨(incC true 13 26 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 65427989127267) (leaf 50064736314))) (.fork (.fork (leaf 4588003) (leaf 85222151577731)) (.fork (leaf 55237185) (leaf 134702859460661)))) (.fork (.fork (leaf 40266702889) (.fork (leaf 4374837) (leaf 139103322218709))) (.fork (.fork (leaf 109411541508227) (leaf 52642485)) (.fork (leaf 4440477) (leaf 57072417))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85216110796819) (.fork (leaf 136904835670185) (leaf 56154801))) (.fork (leaf 45099130993) (.fork (leaf 35738356146207) (leaf 443375084243)))) (.fork (.fork (leaf 62127843434573) (.fork (leaf 140204444672215) (leaf 57990033))) (.fork (.fork (leaf 76424849481731) (leaf 1257824460501553204927940493436)) (.fork (leaf 53286355050) (leaf 55630449))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 5218508) (.fork (leaf 66524279136309) (leaf 140202833862863))) (.fork (.fork (leaf 4489713) (leaf 67626072694811)) (.fork (leaf 4374835) (leaf 119311307448473)))) (.fork (.fork (leaf 107212249784323) (.fork (leaf 1218209169838954549289179250796) (leaf 87421577420827))) (.fork (.fork (leaf 127008827564131) (leaf 4538849)) (.fork (leaf 72019286745091) (leaf 4440571))))) :=
  ⟨⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 454113813233) (.fork (leaf 42334217674757) (leaf 625))) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 141304224686305) (leaf 62126769446957)))) (.fork (.fork (leaf 16084304263614980227) (.fork (leaf 4424089) (leaf 461630923525))) (.fork (.fork (leaf 445120127705) (leaf 58219437)) (.fork (leaf 140204578889967) (leaf 15971647750865510403))))) :=
  ⟨⟨⟨(incC true 15 31 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 5 (by decide +kernel)),(monoC true 30 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 457335431929) (.fork (leaf 649) (leaf 85221748859011))) (.fork (leaf 30239724216359) (.fork (leaf 139104664461493) (leaf 577)))) (.fork (.fork (leaf 99509359386645) (.fork (leaf 4563499) (leaf 4522395))) (.fork (.fork (leaf 56875785) (leaf 1109271653573455062323789299776)) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))))) :=
  ⟨⟨⟨(incC true 17 35 8 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552))) (.fork (leaf 72018481422339) (.fork (leaf 138005018534011) (leaf 68727732084829)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 117110136348821) (leaf 4440501))) (.fork (.fork (leaf 4260209) (leaf 12644987756547)) (.fork (leaf 141304358904033) (leaf 62125695688749))))) :=
  ⟨⟨⟨(monoC true 13 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 86322064891931) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605))) (.fork (.fork (leaf 4366867) (leaf 46173003905)) (.fork (leaf 443777786579) (leaf 124806046703747)))) (.fork (.fork (leaf 58039191) (.fork (leaf 4555261) (leaf 119311441272983))) (.fork (.fork (leaf 43433863536647) (leaf 643)) (.fork (leaf 53762445) (leaf 54429248413699))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 29 11 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 57629541) (leaf 4465183))) (.fork (leaf 140203907735783) (.fork (leaf 120406926254107) (leaf 464584073995)))) (.fork (.fork (leaf 47380054034) (.fork (leaf 4374849) (leaf 125909316690019))) (.fork (.fork (leaf 54843921) (leaf 137997098901595)) (.fork (leaf 836910939368709853920291733522) (leaf 58384705))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),⟨(monoC true 27 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304224768237) (.fork (leaf 1158785629363652716749034913876) (leaf 437468783299))) (.fork (.fork (leaf 4489631) (leaf 57432909)) (.fork (leaf 141303419248833) (leaf 99517815234611)))) (.fork (.fork (leaf 89619258433539) (.fork (leaf 51129505521691) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 62129856897071) (leaf 16408563441617887363)) (.fork (leaf 132507057823917) (leaf 87421711769627))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56515293) (.fork (leaf 1105924) (leaf 1188490447982663666200514658400))) (.fork (leaf 54499815) (.fork (leaf 7129) (leaf 1262776220732490710621275799678)))) (.fork (.fork (leaf 85218258296859) (.fork (leaf 16079760531812474907) (leaf 136904835899561))) (.fork (.fork (leaf 458677773053) (leaf 106115288703129)) (.fork (leaf 657) (leaf 33538661785629))))) :=
  ⟨⟨⟨(monoC true 21 6 (by decide)),⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 10 4 (by decide)),⟨(limitC h true),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 18 37 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473333) (.fork (leaf 473711993635) (leaf 138003542139035))) (.fork (.fork (leaf 56924943) (leaf 4489665)) (.fork (leaf 55531042086981) (leaf 4407779)))) (.fork (.fork (leaf 4456849) (.fork (leaf 95115071037483) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel)),⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (leaf 4522433) (.fork (leaf 4440547) (leaf 4489617)))) (.fork (.fork (leaf 101716973625397) (.fork (leaf 138003676356763) (leaf 83022725570691))) (.fork (.fork (leaf 121506572230805) (leaf 4407807)) (.fork (leaf 70926889590849) (leaf 85214231748627))))) (.fork (.fork (.fork (leaf 16084282273381965851) (.fork (leaf 128108474212521) (leaf 56007327))) (.fork (leaf 136902151184565) (.fork (leaf 44562194537) (leaf 68723570810925)))) (.fork (.fork (leaf 442166977231) (.fork (leaf 56628540203047) (leaf 57842559))) (.fork (.fork (leaf 123709890961621) (leaf 62129454243881)) (.fork (leaf 55597677) (leaf 42548682827)))))) (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (.fork (leaf 1228109365533442170262822191216) (leaf 107211444477955))) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 16404059292234702979) (leaf 139104396091565)))) (.fork (.fork (leaf 86322065858587) (.fork (leaf 140200551768223) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 54516201) (leaf 4588023)) (.fork (leaf 138005018271867) (leaf 130303738617901))))) (.fork (.fork (.fork (leaf 51004375112) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))) (.fork (.fork (leaf 434381398715) (leaf 141304358904001)) (.fork (leaf 87421576536091) (leaf 59930162339885)))) (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 103915996946589))) (.fork (.fork (leaf 689) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 4588029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54225993848) (.fork (leaf 55794309) (leaf 4407735))) (.fork (leaf 43219853397) (.fork (leaf 440421933773) (leaf 472101184289)))) (.fork (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 4473219) (leaf 34636831121435))) (.fork (.fork (leaf 4538825) (leaf 120409073868827)) (.fork (leaf 56728311) (leaf 46732801187861))))) (.fork (.fork (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (leaf 137997098901563) (.fork (leaf 1247920940039696207939779362936) (leaf 139105066770555)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 85222285795459) (leaf 452503003883))) (.fork (.fork (leaf 601) (leaf 123709890928797)) (.fork (leaf 109412615250051) (leaf 52828443)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 467537224469) (leaf 85218258280467))) (.fork (leaf 67627146567755) (.fork (leaf 673) (leaf 69823350956079)))) (.fork (.fork (leaf 54139323) (.fork (leaf 1143928535577249675705230409806) (leaf 140204444672183))) (.fork (.fork (leaf 89618989211651) (leaf 4506029)) (.fork (leaf 96211495673899) (leaf 1005271996146404660473263865878))))) (.fork (.fork (.fork (leaf 455724622579) (.fork (leaf 42817151055) (leaf 35737953542185))) (.fork (.fork (leaf 123710025097375) (leaf 4506097)) (.fork (leaf 470893077275) (leaf 67626072629275)))) (.fork (.fork (leaf 99509627953203) (.fork (leaf 107213323526147) (leaf 4243787))) (.fork (.fork (leaf 102815008776219) (leaf 141304358510783)) (.fork (leaf 4227393) (leaf 4563499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54696447) (.fork (leaf 72020360486915) (leaf 4489723))) (.fork (leaf 51809779796) (.fork (leaf 4588005) (leaf 55450203)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 42145980485) (leaf 57285435))) (.fork (.fork (leaf 4407727) (leaf 141304224686273)) (.fork (leaf 16079800114231795843) (leaf 4456857))))) (.fork (.fork (.fork (leaf 56367819) (.fork (leaf 106115691307167) (leaf 124801751244899))) (.fork (leaf 54352341) (.fork (leaf 476933612333) (leaf 140204578889951)))) (.fork (.fork (leaf 70927023808577) (.fork (leaf 15976165094388424707) (leaf 128108608430249))) (.fork (.fork (leaf 106115288719541) (leaf 43756789853)) (.fork (leaf 67624059232283) (leaf 94018647187587)))))) (.fork (.fork (.fork (.fork (leaf 53926305) (.fork (leaf 139104664330421) (leaf 4571523))) (.fork (leaf 4440523) (.fork (leaf 4538779) (leaf 48453926946)))) (.fork (.fork (leaf 129207851573347) (.fork (leaf 990414902064831194602836918288) (leaf 450892194535))) (.fork (.fork (leaf 137996964618299) (leaf 4424185)) (.fork (leaf 1049843277505555235159850156072) (leaf 4571561))))) (.fork (.fork (.fork (leaf 139105067229307) (.fork (leaf 4571585) (leaf 49796268086))) (.fork (.fork (leaf 4506083) (leaf 4538769)) (.fork (leaf 55220799) (leaf 134702591025205)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 1020129090227928585098253926428) (leaf 747749031476021552104815771662))) (.fork (.fork (leaf 70926889525313) (leaf 85216110829595)) (.fork (leaf 15940131898786537499) (leaf 136905372803241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136901614280873) (.fork (leaf 139105067245789) (leaf 4587973))) (.fork (leaf 66527500754985) (.fork (leaf 55614063) (leaf 140202833862871)))) (.fork (.fork (leaf 53565813) (.fork (leaf 52232238784587) (leaf 4424177))) (.fork (.fork (leaf 57465681) (leaf 22541129293831)) (.fork (leaf 123709622493337) (leaf 107211712913411))))) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 1104319288916514748262704726078) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 54663675) (.fork (leaf 72022507954179) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 4243837) (leaf 51407077454)) (.fork (leaf 453979579121) (leaf 623)))))) (.fork (.fork (.fork (.fork (leaf 53205321) (.fork (leaf 141304224751841) (leaf 62125695672361))) (.fork (leaf 16516610251866202171) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 42686259806) (leaf 70927023349823))) (.fork (.fork (leaf 444985893593) (leaf 100617059377319)) (.fork (leaf 58203051) (leaf 4391295))))) (.fork (.fork (.fork (leaf 4473239) (.fork (leaf 457201197817) (leaf 4522423))) (.fork (.fork (leaf 55528894341157) (leaf 136905641205941)) (.fork (leaf 57662313) (leaf 575)))) (.fork (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 140203907735727) (leaf 4440475))) (.fork (.fork (leaf 464852542219) (leaf 99515801968661)) (.fork (leaf 48051224604) (leaf 54430859288579))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (.fork (leaf 137997233119323) (leaf 4243795))) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1049843277800734667185862017064) (leaf 140204578660475)))) (.fork (.fork (leaf 50601672770) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 139103322218653) (leaf 53008689)) (.fork (leaf 57105189) (leaf 131403384741935))))) (.fork (.fork (.fork (leaf 141304358969569) (.fork (leaf 35737416622125) (leaf 85218258542619))) (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 138001260109979)))) (.fork (.fork (leaf 45636067449) (.fork (leaf 443643552467) (leaf 124805644050563))) (.fork (.fork (leaf 58022805) (leaf 127007083520135)) (.fork (leaf 53823291506) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 4588017) (.fork (leaf 57613155) (leaf 136904298930329))) (.fork (leaf 4432411) (.fork (leaf 16228415060087103611) (leaf 120406926319643)))) (.fork (.fork (leaf 464449839883) (.fork (leaf 129207986053219) (leaf 137997098901619))) (.fork (.fork (leaf 72020360519683) (leaf 4588027)) (.fork (leaf 52212482138) (leaf 437334549187))))) (.fork (.fork (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 141303956250817))) (.fork (.fork (leaf 76425118900227) (leaf 18143888236565)) (.fork (leaf 16516663028424859803) (leaf 138004481728715)))) (.fork (.fork (leaf 105015642808479) (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 58399683) (leaf 140204578824383)) (.fork (leaf 85214097530891) (leaf 16079734143533146123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789388457) (.fork (leaf 458543538941) (leaf 136901614297269))) (.fork (leaf 655) (.fork (leaf 67623924883483) (leaf 53959077)))) (.fork (.fork (leaf 473577759523) (.fork (leaf 583) (leaf 101716972740661))) (.fork (.fork (leaf 56908557) (leaf 4424129)) (.fork (leaf 48856629288) (leaf 133605897822307))))) (.fork (.fork (.fork (leaf 55073325) (.fork (leaf 935920755438411884356153589818) (leaf 4497955))) (.fork (leaf 58384761) (.fork (leaf 4555177) (leaf 140204713140347)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4555201) (leaf 4473315))) (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 105015105871919) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 85214231748619) (.fork (leaf 16079778123998781467) (leaf 458812007165))) (.fork (leaf 101716973658265) (.fork (leaf 665) (leaf 35738356211759)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 473846227747) (leaf 72022508199939))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424149)) (.fork (leaf 52883652708) (leaf 455456154355))))) (.fork (.fork (.fork (leaf 635) (.fork (leaf 35737953558581) (leaf 68727329169461))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)) (.fork (leaf 123709622493385) (leaf 80823433846787)))) (.fork (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 16516663028425121947) (leaf 86322065793051))) (.fork (.fork (leaf 56531679) (leaf 792339658304644129070137081888)) (.fork (leaf 4424161) (leaf 54532587)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481663099) (.fork (leaf 940910596906454227163330347068) (leaf 1119166712108040132263515553860))) (.fork (leaf 55401045) (.fork (leaf 615) (leaf 767577834835439090877182820374)))) (.fork (.fork (leaf 822053845287203943693542785036) (.fork (leaf 141304358772929) (leaf 35737416605737))) (.fork (.fork (leaf 102814739554331) (leaf 68726792233005)) (.fork (leaf 16516627844052246619) (leaf 1010224360840251973481320841240))))) (.fork (.fork (.fork (leaf 139100905971885) (.fork (leaf 124801482793059) (leaf 5014110))) (.fork (leaf 54303183) (.fork (leaf 4407759) (leaf 99517413531813)))) (.fork (.fork (leaf 58186665) (.fork (leaf 141304358985975) (leaf 54494462076))) (.fork (.fork (leaf 4407703) (leaf 457066963705)) (.fork (leaf 645) (leaf 29140078370853)))))) (.fork (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 138005018599603) (leaf 57645927))) (.fork (leaf 68725718556749) (.fork (leaf 99509627953173) (leaf 4497955)))) (.fork (.fork (leaf 4587977) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 129208120270947)) (.fork (leaf 54876693) (leaf 137997233119347))))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 140204578857083) (leaf 124808194449539))) (.fork (.fork (leaf 134705812644067) (leaf 98416693764227)) (.fork (leaf 55253571) (leaf 134702322458677)))) (.fork (.fork (leaf 57088803) (.fork (leaf 105015105675311) (leaf 4588031))) (.fork (.fork (leaf 85216110796811) (leaf 16408510665058967587)) (.fork (leaf 56171187) (leaf 45501833335))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87420906365063) (.fork (leaf 443509318355) (leaf 58006419))) (.fork (leaf 107211175518211) (.fork (leaf 4440573) (leaf 4587989)))) (.fork (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 639) (leaf 140202833862815))) (.fork (.fork (leaf 4342049) (leaf 4530727)) (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 16480616639220310139) (.fork (leaf 4440557) (leaf 120407194820635))) (.fork (.fork (leaf 45631544647683) (leaf 4407743)) (.fork (leaf 46843117578) (leaf 4260161)))) (.fork (.fork (leaf 4588001) (.fork (leaf 58384685) (leaf 72022507970563))) (.fork (.fork (leaf 4522491) (leaf 1158785629363639204299945443412)) (.fork (leaf 4358525) (leaf 87421443301511)))))) (.fork (.fork (.fork (.fork (leaf 454248047345) (.fork (leaf 629) (leaf 4210999))) (.fork (leaf 67627683438675) (.fork (leaf 141304224555201) (leaf 4358529)))) (.fork (.fork (leaf 16228362279233740827) (.fork (leaf 138004616012003) (leaf 4473241))) (.fork (.fork (leaf 461765157637) (leaf 140200686117039)) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960))))) (.fork (.fork (.fork (leaf 445254361817) (.fork (leaf 4407799) (leaf 58383297))) (.fork (.fork (leaf 66526426882133) (leaf 85214231765019)) (.fork (leaf 15971660945005240323) (leaf 136905372803301)))) (.fork (.fork (leaf 55958169) (.fork (leaf 101717107974313) (leaf 653))) (.fork (.fork (leaf 67624193450011) (leaf 111610833232003)) (.fork (leaf 53942691) (leaf 99513654485013)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 4571547) (leaf 56892171))) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 129207851311203) (leaf 55056939)))) (.fork (.fork (leaf 137996964552795) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 139105067163771) (leaf 4596271)) (.fork (leaf 4555235) (leaf 4571537))))) (.fork (.fork (.fork (leaf 452368769771) (.fork (leaf 91819355463811) (leaf 96218475782191))) (.fork (leaf 4210991) (.fork (leaf 85218258313243) (leaf 15935627749403353115)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 136901614280857))) (.fork (.fork (leaf 54122937) (leaf 140204444672231)) (.fork (leaf 473980461859) (leaf 74225826193411)))))) (.fork (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 139105067180253) (leaf 455590388467))) (.fork (leaf 53582199) (.fork (leaf 4456945) (leaf 470758843163)))) (.fork (.fork (leaf 89620063739907) (.fork (leaf 69826438291503) (leaf 16476099295160590435))) (.fork (.fork (leaf 87421577486363) (leaf 125909315919971)) (.fork (leaf 46440415236) (leaf 792339655980340863884071403552))))) (.fork (.fork (.fork (leaf 4522465) (.fork (leaf 54680061) (leaf 58384669))) (.fork (.fork (leaf 72018749874179) (leaf 4407803)) (.fork (leaf 4268551) (leaf 1119161876109595754168954421316)))) (.fork (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 41877512257))) (.fork (.fork (leaf 122606218076311) (leaf 57269049)) (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243739) (.fork (leaf 16512106102483017787) (leaf 56351433))) (.fork (leaf 54335955) (.fork (leaf 96218610196615) (leaf 476799378221)))) (.fork (.fork (leaf 141304358985919) (.fork (leaf 15976151900248694787) (leaf 136904835915977))) (.fork (.fork (leaf 4522391) (leaf 55827081)) (.fork (leaf 43488321625) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 472369652513) (.fork (leaf 68725718491165) (leaf 38655893521))) (.fork (leaf 4538755) (.fork (leaf 52228882915351) (leaf 132507191861423)))) (.fork (.fork (leaf 4489627) (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718))) (.fork (.fork (leaf 54431396159491) (leaf 990414902064898750246649135120)) (.fork (leaf 55024167) (leaf 137997233119291)))))) (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (leaf 117110136316053) (.fork (leaf 452771472107) (leaf 467805692693)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)) (.fork (leaf 460288582399) (leaf 681))))) (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 124805778268291) (leaf 475322802985))) (.fork (.fork (leaf 4522493) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283)))) (.fork (.fork (leaf 53746059) (.fork (leaf 138005152948451) (leaf 136903761928345))) (.fork (.fork (leaf 4440451) (leaf 4473289)) (.fork (leaf 16223910910703919227) (leaf 102814740209691)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56711925) (.fork (leaf 133606032564323) (leaf 137997098901611))) (.fork (leaf 58384695) (.fork (leaf 72022508003331) (leaf 1158778375661147563935220793428)))) (.fork (.fork (leaf 4440517) (.fork (leaf 66528037642343) (leaf 100615582834823))) (.fork (.fork (leaf 4243789) (leaf 1228113899115955196763739390064)) (.fork (leaf 141303956119745) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (leaf 80823165411331) (.fork (leaf 16512158879041675419) (leaf 138004481728683))) (.fork (leaf 4571545) (.fork (leaf 56498907) (leaf 124802288148579)))) (.fork (.fork (leaf 133) (.fork (leaf 54483429) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 478410187567) (leaf 131403384971311)) (.fork (leaf 140204578693311) (leaf 70926889590897)))))) (.fork (.fork (.fork (.fork (leaf 85216110813211) (.fork (leaf 16084264681195659291) (leaf 136904835899593))) (.fork (leaf 55990941) (.fork (leaf 106115288703145) (leaf 44025258081)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 442032743119) (leaf 57826173))) (.fork (.fork (leaf 134702322065461) (leaf 4456897)) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081))))) (.fork (.fork (.fork (leaf 451160662759) (.fork (leaf 139105066262651) (leaf 4522489))) (.fork (.fork (leaf 4456873) (leaf 58384765)) (.fork (leaf 70925010083873) (leaf 1228113899115955198964373520496)))) (.fork (.fork (leaf 470624609051) (.fork (leaf 136904298930389) (leaf 89619526868995))) (.fork (.fork (leaf 62129856700463) (leaf 16512158879041937563)) (.fork (leaf 817101480593356630685620125706) (leaf 139104127590573))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102814874558491) (.fork (leaf 4456929) (leaf 72020360470531))) (.fork (leaf 138004481400955) (.fork (leaf 51272843340) (leaf 4440549)))) (.fork (.fork (leaf 55417431) (.fork (leaf 69825364353055) (leaf 41743278143))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 1178595087880760525202285363292)) (.fork (leaf 53188935) (leaf 822053845287203942044074016780))))) (.fork (.fork (.fork (leaf 57252663) (.fork (leaf 141304224751857) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 120406925860891) (leaf 16512123694669062235)) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047)))) (.fork (.fork (leaf 124801751228515) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 141304358985967)))))) (.fork (.fork (.fork (.fork (leaf 54628696190) (.fork (leaf 55810695) (leaf 4473271))) (.fork (leaf 440556167885) (.fork (leaf 29140078338053) (leaf 139104933028021)))) (.fork (.fork (leaf 472235418401) (.fork (leaf 4440499) (leaf 51132995575837))) (.fork (.fork (leaf 38521659407) (leaf 99513654517813)) (.fork (leaf 4505987) (leaf 133606166782051))))) (.fork (.fork (.fork (leaf 54893079) (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 4243797) (leaf 140204578791547)) (.fork (leaf 124808731320451) (leaf 50467438656)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 452637237995) (leaf 134702322327605))) (.fork (.fork (leaf 4972590) (leaf 467671458581)) (.fork (leaf 131404458745903) (leaf 141304358969585))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26941189365801) (.fork (leaf 136905775325399) (leaf 16404006515675783203))) (.fork (leaf 460154348287) (.fork (leaf 138001528610971) (leaf 679)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 54155709) (leaf 4571565))) (.fork (.fork (leaf 4465183) (leaf 945862961526514563876414799934)) (.fork (leaf 118210990497927) (leaf 53689057392))))) (.fork (.fork (.fork (leaf 455858856691) (.fork (leaf 1084492905179650891422031331382) (leaf 66524816023605))) (.fork (leaf 4555249) (.fork (leaf 123709622395033) (leaf 4407683)))) (.fork (.fork (leaf 4342045) (.fork (leaf 16476112489837125755) (leaf 102814740275227))) (.fork (.fork (leaf 56695539) (leaf 127008962797667)) (.fork (leaf 54712833) (leaf 137997233135739)))))) (.fork (.fork (.fork (.fork (leaf 72019286777859) (.fork (leaf 4555259) (leaf 1158785629216065251710269030484))) (.fork (leaf 4391293) (.fork (leaf 100615985504407) (leaf 4440541)))) (.fork (.fork (leaf 53385567) (.fork (leaf 67627683438643) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 141303956250849) (leaf 16223858129850556443)) (.fork (leaf 138004750229731) (leaf 4522393))))) (.fork (.fork (.fork (leaf 140200686117023) (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 478275953455) (leaf 70927023743041)) (.fork (leaf 85214097530899) (leaf 16084238292916330507)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 55974555) (leaf 101717107974297))) (.fork (.fork (leaf 43891023967) (leaf 67623924949019)) (.fork (leaf 441898509007) (leaf 1238016210762704572061983604852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57809787) (.fork (leaf 39058595863) (leaf 762606125262424593148619816980))) (.fork (leaf 140203773255855) (.fork (leaf 1109252612881106658073752371264) (leaf 133605898084451)))) (.fork (.fork (leaf 990405230067978467210733617168) (.fork (leaf 451026428647) (leaf 137996964552763))) (.fork (.fork (leaf 4473337) (leaf 1049828770395719859609753681960)) (.fork (leaf 58384753) (leaf 139105067032699))))) (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 65427989127267) (leaf 50064736314))) (.fork (.fork (leaf 4588003) (leaf 85222151577731)) (.fork (leaf 55237185) (leaf 134702859460661)))) (.fork (.fork (leaf 40266702889) (.fork (leaf 4374837) (leaf 139103322218709))) (.fork (.fork (leaf 109411541508227) (leaf 52642485)) (.fork (leaf 4440477) (leaf 57072417)))))) (.fork (.fork (.fork (.fork (leaf 85216110796819) (.fork (leaf 136904835670185) (leaf 56154801))) (.fork (leaf 45099130993) (.fork (leaf 35738356146207) (leaf 443375084243)))) (.fork (.fork (leaf 62127843434573) (.fork (leaf 140204444672215) (leaf 57990033))) (.fork (.fork (leaf 76424849481731) (leaf 1257824460501553204927940493436)) (.fork (leaf 53286355050) (leaf 55630449))))) (.fork (.fork (.fork (leaf 5218508) (.fork (leaf 66524279136309) (leaf 140202833862863))) (.fork (.fork (leaf 4489713) (leaf 67626072694811)) (.fork (leaf 4374835) (leaf 119311307448473)))) (.fork (.fork (leaf 107212249784323) (.fork (leaf 1218209169838954549289179250796) (leaf 87421577420827))) (.fork (.fork (leaf 127008827564131) (leaf 4538849)) (.fork (leaf 72019286745091) (leaf 4440571)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 454113813233) (.fork (leaf 42334217674757) (leaf 625))) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 141304224686305) (leaf 62126769446957)))) (.fork (.fork (leaf 16084304263614980227) (.fork (leaf 4424089) (leaf 461630923525))) (.fork (.fork (leaf 445120127705) (leaf 58219437)) (.fork (leaf 140204578889967) (leaf 15971647750865510403))))) (.fork (.fork (.fork (leaf 457335431929) (.fork (leaf 649) (leaf 85221748859011))) (.fork (leaf 30239724216359) (.fork (leaf 139104664461493) (leaf 577)))) (.fork (.fork (leaf 99509359386645) (.fork (leaf 4563499) (leaf 4522395))) (.fork (.fork (leaf 56875785) (leaf 1109271653573455062323789299776)) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)))))) (.fork (.fork (.fork (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552))) (.fork (leaf 72018481422339) (.fork (leaf 138005018534011) (leaf 68727732084829)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 117110136348821) (leaf 4440501))) (.fork (.fork (leaf 4260209) (leaf 12644987756547)) (.fork (leaf 141304358904033) (leaf 62125695688749))))) (.fork (.fork (.fork (leaf 86322064891931) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605))) (.fork (.fork (leaf 4366867) (leaf 46173003905)) (.fork (leaf 443777786579) (leaf 124806046703747)))) (.fork (.fork (leaf 58039191) (.fork (leaf 4555261) (leaf 119311441272983))) (.fork (.fork (leaf 43433863536647) (leaf 643)) (.fork (leaf 53762445) (leaf 54429248413699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 57629541) (leaf 4465183))) (.fork (leaf 140203907735783) (.fork (leaf 120406926254107) (leaf 464584073995)))) (.fork (.fork (leaf 47380054034) (.fork (leaf 4374849) (leaf 125909316690019))) (.fork (.fork (leaf 54843921) (leaf 137997098901595)) (.fork (leaf 836910939368709853920291733522) (leaf 58384705))))) (.fork (.fork (.fork (leaf 141304224768237) (.fork (leaf 1158785629363652716749034913876) (leaf 437468783299))) (.fork (.fork (leaf 4489631) (leaf 57432909)) (.fork (leaf 141303419248833) (leaf 99517815234611)))) (.fork (.fork (leaf 89619258433539) (.fork (leaf 51129505521691) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 62129856897071) (leaf 16408563441617887363)) (.fork (leaf 132507057823917) (leaf 87421711769627)))))) (.fork (.fork (.fork (.fork (leaf 56515293) (.fork (leaf 1105924) (leaf 1188490447982663666200514658400))) (.fork (leaf 54499815) (.fork (leaf 7129) (leaf 1262776220732490710621275799678)))) (.fork (.fork (leaf 85218258296859) (.fork (leaf 16079760531812474907) (leaf 136904835899561))) (.fork (.fork (leaf 458677773053) (leaf 106115288703129)) (.fork (leaf 657) (leaf 33538661785629))))) (.fork (.fork (.fork (leaf 4473333) (.fork (leaf 473711993635) (leaf 138003542139035))) (.fork (.fork (leaf 56924943) (leaf 4489665)) (.fork (leaf 55531042086981) (leaf 4407779)))) (.fork (.fork (leaf 4456849) (.fork (leaf 95115071037483) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,118368613908542942973959,984185451737702101558333459,120139825651574157971477,984185451792022408108281879,120139825651606370488345,61012657446417443157702017767968817,15575365796859955,868114404225655702935146565,65212574134726567180014444449890,127596536662731886695,955101107435453978611821,3961659608259595000986059673711,958347734392426859696240,14383355602767994,65224772192703983350294616576144,127596536630518583447,116292382422731106390168,8451416384296620163979120795,8448998237527640862274719901,8448998237509485726276882590,2520761214370643857659362973193361171407852240965811,8451416384296690532723298485,559878120757257931113495510918467797,65212629745314269452956480934109,126803903128046244071,147384471784,109803245801,646587697102668625230563895610521265918483599561593068,8212023098997335974059544821,3822993396831870252159535780086,4476666848432160529054060122359,4476647504438383016675815592184,38386766073,38923702522,40534511867,45366939900,49125495037,51273240830,51810177279,52884050176,54494859521,55568732418,56642605315,57179541764,58253414661,59327287558,59864224007,60401160456,62548906249,64696652042,66307461387,66844397836,68992143629,170744811790,968393193505261845844239,971639856491031745892624,1895449268497,1901354979602,1907260625171,8451390126077147916300030247,127989809984170758441,70363060031578063471875343061299,15624128417435971,15575371702440260,1038482444534174224814407,8507328170868614942659023202,8451416384314775299976958317,567325449876820817689173205617578383,303476245283290184458277268,955101557795416715661717,65422842598988617373563435979164,14334971185566109,35977850630873488849076213317991452792426919,1761687081384,65232436786385990002377797505453,120541450671,120540664241,122688147891,150605435316,148996395445,145238757814,147384996279,955102134256169019085240,162678575545,281811021314179117142555161706762604986,129132171708,133426352573,114098213310,121467850038112489919,66777630241081226288126799745473,65205003841244140372122434376132,118260847290719539654,121467608145554379212,117432083801528930779,4480886232054729194745616367307785867756,4377205961605675264886958593551009681905,4377160366511079666586123564623488717304,121503834853592470010,13364971520167851645008380788247929477931817347260335886847]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 709643805826857531379769696824625405105153830020925245810669738109468349036642448839557473059419540515876674676525520751684936938546658919238880707805767911180918630438833798746708330994983360660173052515593003719461842856726697669283030282991906485044324502978400822155273858776488128819221940754623097866760804940755522156021909650428631026381704333065536359928961557916726280168614683578346720321723775302569029306334386490691534615885853860915711010297726783797328260882127186373303003271564132065257743969615142872330860189365138222208587906285643648567748040238329962167592669215253620523190892365108536887170718445677448568703570352642170461452672786946273438849988491355403724433408292741900688783583236818875539206363003417177366392386968455185097254576508324552484241060216476170073435384649669491974176224977402523335132952755508366731954392295734628284446811906182600672855758972313545576162693757501269120798523886285006281678046554400306083701335073599456320963990879192634321358357103167764517086636481973254589382677390749234275070203899964029033510844969035566232986060515644176982960399654276700137540812769522326425712140899672573442275219229080697998795741989624631981400252081106430215359235220412452697361173764556425680116774835414610039262491192462011014288478136856535467390220137567192915819865061124620733254624138880385392324917205598602352357378877706680109289618037405494871490699203111527038683688974756039210374615406808733919302209419927892001238353552051415135671300637925132453586854968628703335172129007863716900811087452473853304755492051553671439950516868336237236209239793050692950681970965444462083536116183317182369861163149868534824588487981665376553386241563707178822403278009460998598523918522525627250195552396082818084777821480068206674999895376985077623799517995115336558902204596624761861682228297124494185399291722858568495368931996387202329322167364341870564348872352842800621789422628464241890991537447378532947650261560860860930225381693402594979617689574912013148686027975268560112331761870342465876738996907174413959138578421046164390454475356286694179516458257953432503763447480316894120844997417499669507511296049522552554881127966363234969702829241125865661197762263838291971467705759675854468435536463467471195083995216271757863460051976702822233974481372467371528806656030562826327517303357803539950612103282826096640420713262324994253648542081586949963666220085492132274950812520558441381130644199169277284544749508081804259127145048653658893492758323956478706301243978589683564597855896063332065352303633149562700758190870061876347786852906230200632393371916620546339452028999974115640436170646380124067518685070094157722120300249076527316057549511481545029918333380705111013446956824705616088072773462745481755219033948187254600592038697696389770318420902202656788704110334423752929643751719233836652864719355420822709945184813047044777992211381819055476985471359291817884220536516911251465782157167480807774899254307037191101752050857270247067836371501502180067458985807734543833239120969311321093913108322778970793720157682766206110467952796317377821284240173852615524348271914518342)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [11010154433925007728296008676029152534385249456906875015685,252573684006177816238196290913606439461,65224772192703406889542313153064,66770408035140174480832569905713,8153984033592630577723019828,567244319581955947308330195986780752,106551312390378831843972,281815158975264327168581929053797487256,148461097625,146850484890,150606221979,17336340923218587946995464734906948987864819886379254256323,1840079803076,4511460428695014610265973698532470788820,15324652449207008,1797660381923,1803565961956,15320253865824997,1031704150026294503215848,145237709548,1798198039278,1798735696628,311057201673539447808240220712296157942,150605697783,148997968632,126769088193474859770,1846523040508,1852427899646,121503641340619854591,1834710438656,15223485031093006,25151980588367353846827924534792975,14682447462109972,281811021314183953288591506789509632789,337644682622688423273093138116352283414,121467801659600868119,36711301405308683740428626824088936677217063,15421421283808041,123125328636371276591,15131114779874096,119089606531404501811,126764729727234609972,38682501290526603175637321275183071092642618,4721985020816235739213540194724495856446,3268289863133344097525284803391,70581075010332554258768285504323,1051739546661867618931527,567179788214572678761046820105851727,147386045264,122688934738,15025548778312533,127197027064102097758,8262800935296587160455746402,546815377375663097516030065100559218,148458738547,14928779943711606,122296565148254540663,135573836665,127161046494980150149,1051739115552189626389382,8398524109233535368553403271,8345329897430965788102202248,65661221013495391442298002838409,126372767029025149834,66532747726113773760635432178571,66750630008731279147534376866700,1051738754028333201691548,128386126751916299167,8451413137669663191098037154,1041729071504341245629351,121503834854666343337,126764681347112178602,123918058929422537644,4971874301383395579727426818989,124314230557874656174,8451413137669733559842214831,121936281575574475696,150607008689,127161042247548441522,3367337155829698736964179202995,68800059097207241285037682955189,285804384960600707011213509683399037889,36347989618887512621907166960292802,69235813985132034476676201386948,8533844405090736984523903944,1870148244425,285804709538530755002259443106017907658,69235813985132070505473220350924,69907439983678096490954147075022,271180767299596173712047713839458554831,70581075010332608579074835452883,70581073804653415921418541831124,576414167304310370235277370358830039,15623750214063066,271179793743935201531046476141237638114,145237971940,14981562944295909,35536663516926800410117125085893606,120674974606304744424,69235813991036703948119510979565,2615432446057188704751250910352663596380633772987366651630675873862649,4736615763168766612058005986942802564091,4692738435204877347167925724912848835580,65443336313468968690506807743486,133427139583]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 249817091708079056114282281642105435971050042226289026648891197726556204139007004344257668055922900915778158515805575772264325334143283838545273552202614844493545982676266728667095378323727450572432013935567487833461012115541713301642643445185689566512485939134050449899614403833027100233330119072333551470696750499518482539276220867310849719441695356326085832850665771968346701231013031748161729021976570531621952424491734747350506075800985384898198349002254765477468185644423796273779106188357460020757548874051585400265854829269986609821584483375100397707171939491342919858459108291762248268399970620829221975182411753325040817939413847000454783867921554520016558557039971665755746124936281750374631605953597003137199024157165973165013270475359878462673165025141473940995307262050201927989610959110293673406190433492561347286475276383252058807263430837213769672615330524811916062924596479930660720173101498490274693505578956667574759755385282277685546288143630983866431989302984163834316302812079100786504763119963240638292659576102086594598235046931698902727860829582329831425375507551576648838573124012954326553305113659814969228965837338385421810652547406396470417943500686362088240493775922712009669997005851654973032137513009209807815054771074936260116552654607174773764727067006993500486629915941807879495551393765484764557082196695627037978583102912822057179509534881992613387168993668657151426824941365652794588749202827565233671286143147257924035871771262036323198738557315186231469802800507638872726133085270044731092948730742600018621660097293042528528457213118154989947860840896980977302818199867798288552447990902393339834911538205377573739269084497769403905826428471863693061506968638400289653085109459024801892889048437450928264659195742800054147872978369423007405294882064096637719284316551486035588562716497650364797431089513248757582418287001369137409217354019290540058587603169775392042590138813778157394888570690978207742395058193225704555029211182800397780292126901666576073386590477479339301704252701032718823038561672749717685272021738349699323026442182118293477298365049102852487955278452060482806573674897563478301690271653011641571040235529961601704558804699989830211511256198236548375695401672922649250346198985754691870029140152402361454701041745007990356777303097118909290259067364315266072239682422080315433592547904816759793135867309250149099530239462629626526376378873753223636554824809965839033024038654093624313143347241807016030175019856501834665813538225102535726108332127575047718431538039717246570967553546093995952366554059476525460729344143504104743536664295360644947676059804544081640564387935173653495799764168612322835553036158048940621057015555221908043434903723749986838321001413812524221061368340906432431722021977865188696983557655504443638652990065343151532494129131256426040055203646006794439457094697080640861962067814617041518723027986702098786623237435412461703019447687581162818468524518645533511396398133581164421020389707648740474292254115174012884716922167000724698626412291243414453026705631837771510389985335699960468903486575645681006294484113743750960771645652650366373547406348595462692356807436665057779588710697349977503905142942471356445725113797051788427848)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [297762730898501753997618637309108786176,135576196099,69235815202176403069772645078021,69235818830280045900932190639112,549169008486529847832570688017601555,147387618324,14590089022247957,43893531317140859200334999466349591,303082401606292808860307489078749959193,297767761025218769955777777254577214492,15623756119839773,121900248380509000734,54762345503,82949852973047826185738552011429001487106198213665,9278111914186368618124499584678920667051332645,334986226591506927531424716490396046375,82949496030439603338681261477730124660962980271148,148457952311,14827588903343170,1045270882404120682927173,127596536656289436743,534384122227818504825750915727332432,546815377375663098038447621875536984,127596536630517535850,36348613544294975356125141701497964,38050785728366271037101402263578884733768823,66769729827755370673865559741561,1038482426519775446144124,36347989618887512621907166960292990,69927249525980883532012458185856,8449219597717706340391818373,536274031418560285450951631487210635,534159074525792816249172330733999246,7962950731998134565216294034,1798197318819,122296560900822832294,1051739561584473791108263,576495316749756603471949587488773306,4646336825053666954309271387596708222139,34400759437766595860423767918646482,1845984662740,1038482372476579113145557,1845986104534,546977864433459540506284932137587930,35340325142442519141772122870164344208483644610198423570934682708116346102,1857798706423,1031663868564554741028091,271180036934751020713509114522490377470,1031694024579704590013697,188762951406608727174109169737261257986,133425566979,546983421019207777721798726747526404,546815377375663097498015666591077643,36843219267795362675362925625846749343094043,65442727014413161053036656825631,212692057483966287548131021742082004260,7932994252207748413214790949,3803107770711970567280909096230,3070233959825051595828614075687,8451637450077511537241462059,14836409692427564,200236474558579816371941751976434034996963867858225,8207659807779973084289296443001086775107261749,91719353473286730510030077270959632188551960040760,69927251863552292394157164565818,8207659807780135383183833690955486638293357884,4437086614293784211702045218165,65442698000193490301936463877509,69829972844631310943404357072863491415957779461821109064465856951048991575854192258147844054116373676239930123482407474687]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 69207305517212511724319078755292547583339253539473435938195598636687457569935596554940023207090651411118161757207308282878921780626100370952917687197193496198193897570450132744180249387219344538953169530390195025287525127909550154616415877605804930944559752470129337696257297499179250398886650031213005400982586001350965753276203656669704111621833974811717649243939154645689408688216568419920077600803092330693252810399485919167237266541660814980171873274080955778712749850800761769999305939215764206938630127660243428044873651722334024740846868690956463549965782320345226490406105540292520585135680973400717467220173096687652609346465920588817838396961334064130261860461174842324791913392989554913589970848967686517816392258178271239321379161977446524953847717286203662214229590551085076211181997442865787960831579520437686990893929757513728395490292193801701628857594462095466195066565957639617971922669999702180810407094754754479394490533997778572923438568559450925152863540759027264955816800848032534026826890962288020371638233294831663895967986704410209280245324331621318981547035769391623962784419115765818812654800508379864400659364691859953795602259917931817932179904880589261122272654434122488407134135490094057534097729377183081890767895938949073971271509291363250562726210378257742741062944480042636449630831442135156206396274071205814829678299735399479373727509443291848230537157342399276185568673752678792504126533893020048073826782132158729794613312642060405241128488733191248034653787549269512101464367922519736403225685814762228817150168177770075038577464831900020107641457763190705989469338243885627655554792454117839934247007425527510854310754751134721331215532313424928132984465375985998969509105224412176155376135363975885848461512145934381425613526438786614701274168398112025034995146991376813814841081747926619533090193712553821993595054395515344083149548995252453616565253246982551447460681069776678847707214537942033935232895909176441926906040044686843788843211306494912311934168442445805659802498752374541864273945714712778001636623198905863665218054098897105488790758992278460179882641680116392573706239980661130583688448616122459827150032159035328366653698403676223209186577368484527164179854125987513156873488399583204647894955937438742004544420116797647523192123938587914699493304280863353627194122970117706032129262487153724573233203555178316981784372474446050019328976803563429511482681152044722430969071191320309644413385720240475428381843581071307595418685915461008579190403821335398048177279676045398895515649374879119589856213090521765698825111985528563946655233598357043118249589381590339260488202654545568729776730586560137992054551704704925326646772286210925594527352264524477726021969174333403929084983142619199601677208683496387559441589322562838319892963157728869260855856743733546163104365958011715686080684921755824802976858027748069873784227161604026622148178294114123638092140018776371093101398922011983185729344345406455766774565320087127947612189514679511084896133828848247979642260195501190696714)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [568964071288992017103140211120081486826334729513147462417804735002054559307034088941783757648488455837200,961890536075294134081045,4991683760158820886944415487510,21125782202617837275081437944287937717476386367292413507,66769769722307417956628325045833,64551332811331583524060514063952,67225283297370470071189391906391,128386078372599273055,67225283298551061691906803209833,2463372205931377650703906248199211894749176329770645,2521466896015238504459447028699569189239158430865052,2472506591164653256699623586803573708080684690675358,4575714142308998702820921644732,5358039045545741793034449819326,373572926939855612847598104789332007493302650327950485831642093251,575683032042435236985793551324164001640230493277338033047304750022775083432005305425290970000938584086213,147385456327,559878120757249813249022404493907663,2480179474760683034263248623775449149475219554014942,4338039321449963725856814864095,4337971620718603565688125331168,4393114347883841830673977110603407398629,274454940333379726998607596,421294367103650763676086441013646765377083013492206781189237249784,123918058931033347834,4912455596463784758257938601723,36348613544293647100473241506715389,303472702211391326654404354,303467979844908465599125255,69235813991036703948121926899464,4480847938865397509985315838712201975561,8451637449356935600889206538,297762730868785148278061427591389943563,40891873363221060489675868710016781,37970849813664483375029323816408846,34400759437766595860423767918647055,36348603640773775629367404450027280,25962752096817538778953089885312786,36348613544294089912409603643021075,25962742118342495460176383590799124,3961659608259324778411347678998,3644650234838908665822849799961,332327446071478709594743429250420479770,4991683760158784831759117457179,4991683760158820886948710455068,288462110706147077643479683010251003677,4753961791930654664802058639134,4753999269073784576075503769375,4753999269073820604872522733344,4635142516864261006841076127521,4991675297235325671585865275170,273838817444890227954842297307277170467,327010534009101211001715308070612408101,3961620920271913868842934474534,3961659608259595000986596546343,3961659608259595000986596677416,4753999269073820613668615755561,4912455596463820795857493038890,4912455596463820787054957565739,4912455596463820795857494087468,203386325649000752713786837833012025133,3367337155829644687171580991278,24442929023264137740715545895560795287713191727,8451637450077511537240414003,1774036621109,1810011363126,1810548299575,1834173503288,1881960847161,1894310385466,5486784809631421341623958738747,44785719597174923942692205560665916,44461201043516497215909049540089661,44947978874004137306083783570954046,364226483506657303170946981609704625983,45434994447018386152554990564087616,44786076203709068153779755927017281,45435113311025921607346067968169794,44461557650050641426996599906441027,372204610532911740553959383720701826884,38803181887362579871762539768573828396357445,2885697494123683176276423204935830140753734,578212002633638396551788109022762823,38803245693227757678421519636638503999543112,2918428407213271075427887035313955492239177,4736724327786593931330864671223300691786,356253467677403672176368504069425141579,146312173388,146312369997,146312959822,5397653126802873961831221794640,44217812128272677170821682524657490,44217990394058842542234905365321556,44218069622222537542325996582737750,44218049870799285927118155486926680,44218168734806821381909232891008858,139865724763,139865790300,139865986909,139866052446,2836760639152245844196677129530331121489760,42269433000960491897992718200412002,42269789607494636109080268566763364,138791065445,138791327590,145236924263,145238234984,145240069993,43893650181148394655126076870432619,359576944572955039761373216648038553453,5556109451831402637018309695343,45515886342906384077954306606962545,45516064608692549449367529447626611,142551848820,2891205817859595998350817066719414035322742,144160364407,43567764709544059176629656340797305,147384407930,5437267208060006130627993769852,44542568424457712653901311507502974,5476881289317138299424765745024,44867027501375695995801217406474114,44867086978116139380684467528079236,148998231941,45029346254945352744076045538367367,45029465118952888198867122942449545,547221897164575450549104420306556810,126332283006326478731,69235813992955435547764557420430,554279670540058541479223159622309776,554279710154139798683449550432212882,123125328637445150612,36962998660951939142250800645802330245306263,127989809983096887192,8615846824533484254498002841,118693294010553800602,119053577582696929180,123125280256248846238,36957516257243301556302081193734913648596897,36843219267795729181776880734129774940723109,36843219267795768795858137866298572786440105,554523564621892117937061686239762347,554523564621893003380777224298436525,561419256983909586887471350719551407,124710789224084608944,125539504332078913458,125503519518209742771,125539552713275217844,4586521565253371375722615702271308928951,127125013299914676153,127989761602974455738,8533633080181671171888519100,121467801658526996414,119053577583770802112,119089610778836277186,120710959421247788995,536106255205041478798066194369845188,7991968198422224904444123078,543245722803021975134784728443492297,120711007801370220492,543652193074331871110774166021543886,36707063117466211323382298278714298566023120,36472992052585609469737219363277668569782228,3049092192575986951805936803254530428999638,2967424424514961720574726897470906058250201,3010980567480841843898038847222172389316572,4476666850645913948481252333534,4476665639506340921022762555360,27422946905149826026989548906584035,304413576891686010984105447355374999526,38620203875944978200125131056846824,34401264526975211570229864595396586,34401264526975211570229864594413548,34401264526975211570229864594413550,34401264523347696187571036261455855,34400789154372610601545474997753841,36186334530543126292360011998664691,36348613544294975356125141701498869,36348613544294975410179333151954935,25962128096456232452716146101065721,25962752021863695240988312292726779,25962752021863695186934120842270717,25962752021862809743218582783793151]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2902395429114566315333644866308043019890273718720674958326903241813068748526190100543663615947075990952156375743782235573382981937124321958724565447607467518019192282066943289206724866905541513732580497121622432094807538576794551133544193177396736706362830701414917370239471556526839371754398597500907018270223211382218049457385146445848598526129523994799783413392363963527237374713702938719011983913377263263505142738636911339020804506816066419311322855973790302818569977075798442311302688985220120069421916154891213827835702149802592879675623694191116928550393743359873223244267933589791699538980358133950254266892755157214985282034124135668607292429941887373018760065003829728430492854143890620983266484530874041988361549559545829006233860320375324568369012802551737349437845038630878037942935098701946514192874123540483560207079606182834451404792711366033454060190204576774371317600445139976113612571509291347196618648807675030414622771661028099484895507340459142852332811538653272363647282461257375369682640015278222754731613226418005324392235663407777084287832562453831409974219805913508131178619082956808498965673696563594646103601719558782972312939915076540033871466227596345764507961518269474991143235972588292116672291441002518430008208782714489912215398632418360652658410799939503366841576893736369242149071975499773799206499345072195152229434034603461782365638086636802593653384111534567681856287330459030288717690531670758394911340950919695903132148293568504248053610415021065107850117137607037597774705760292366967683119628216016298071405126332624241111786259758777736580888400579158574336375328498314624670381107794542448108135017594671054975749343586160404022380305009181054635754655178749084597179317956611080617440503448798509435185385521978647145134913617036995777754236272256765748086509618212524472686458125997279900214658028642997200676861872154142701865142908246903735153229533501429922450746117744129573105047776064626264118050012567863656468220890922043552455464410695087167620551600616838808838774303398336635125147320984112417841173605375953241401879968027486085922878905002509786525650221161185458596094150940444584354534405273695513246358442539245182047532887685924106068622925199618543072975778579495700280339948027278080694226016842251079685048993973544044497147765569523121857503810953505397649251630520605337517995755369221616262604022768544407035085118979997732901356577416379367907075164439081161133884408819041308812673182808193166477755320364011188908932814237778684707502733077586184327310573110872412657165543127166133659110827586454732625622084034312238656524601711094968174471276351427377494804818589341329991938289079603701144769319860376356861054943409636688211478410721541724439307701540915876986941664463368598133336713254231222495929221415447575399870318906899005462226888182177766775637332953065839700883593776078260218655097843999697377183723427315945197896960255234120803208288674450490433079265826950726239936909878265186711127387962194661235427955198040226035959006766643728006927826606620448564289933098295197755868114990897592098189245031814958047239043982241809528515015712285413884491101049993114904191378892870702479416349043268408375676345384745671732055550058173373332148929400347190036201226921671629085436117972470293040278071367689992896352127219113114993136958210892924422018350712024463984165380764156848407062606888007099274856518419575056980286824218704056425338840037689946101460530993158555129943102589741169725225361545984417946269976958985327193560730468705687503351487530370478653485933581619902167102310340694124735246627007187894534728)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [26773998937976510772478590708946944,40729594281769217737377141439010817,32940752769725387986456499514873859,2221506862569480368939064305894112898062340,3005544026357473576047363135114132470994950,3049100169323353699370675084865398802061320,2967408469316297797656129390274429104003083,362234994638955640049776236956856424462,2967432401262328468139465179081774431311892,2923826401698396404566079134471789784668183,2989207814126987973786964487987984642775066,3021877579969678622293605116270857345144861,212681753306747125441132805437084669984,9278095577309442995083010920232329912539944993,38972980461336140863850325396647005876913400180068670547793955,10125670902153271891928864926480728108027713572,51427535046832368612803520631548677414194703795435378766780453,536268514478243915729428002826721336,34400878286055439148925267734698049,2447661063330048512720323292452462393105862191323209,4393631044447306821267556670860109387857,159846166259418120406864645832629209865412164065969762834527,69909253375505328485190044751971,8533844406189608695457749093,8262774666142148477591558247,1372732979489838561753314787516520535555443749035060507623659638,69691375927705657841269740214392,271180036964486970131713954655714941049,302791629366084795840906126391521210595425753215,65442649639618210278676862441613,1051738321682768973371541,38802234160703069720050854289918312078743714,81963795899049060263582316836150626851599763541182996311447716,10005346179083137239206825704513470441249777844325100296358,1200322533848503397653905543565075848527577961305217194,314843668570594936916512836485870082025596557489,4599149231114205817874425158196218927288,8478009210553279853588748475,2554350861391875654152300898329884454935702467025089,961889959614541830658242,8151553195445514046972729540,8615847119681389467405228231,8378088718297923307643627722587994306024989819449362803825397527156210196324964605721534840019174,68344497162750221343874805242089,36711272116779049321689354387828051072358643,23684758059905810418489893410295223799673428212,2528409028792560293320914531654972092028877904386296,565232676908339335781865885956938004,4481356459755930396146737506885061155101,250681390148451862186291525655141008399938740583395044556876502662182123741815813547235627,35977481770104668449321094406041303607515438,8534839054684247048303483189,1051739150345100408494391,4736713131391332170481079675160967387448,536331471165347983835383558224058682,36711272116292271491197582010808023988148544,572681550304903623136531133438466378,35988370805846138451123387977271426370607435,70580908382810644895949970020686,169727697506921728577482443953664668052730726462192124795221,4722649634814009722271933780220228704599,559878120758468183801602772959041885,1393962083591657975272665940582864705296735,9278095577309442995075756332152847825489926500,38944752140164938215969236926339430,1354612163808213540377919031272706220780644414152869779999922537,212686864563100137711684613937781184874,559878120776602071095822210579634545,44866611522087620568610942036580723,297767842768886324823196557418796849524,44217574414771062262949809348254070,281815159004983351772886099363722729847,8424816769656296485252340088,8478009210553350222332926331,1038482426519775445096830,8153984328740476376199305599,2464468332159333290649503320223634151472577061689730,2448391814148713963530388027551967080981208395520388,1041729107541934894619014,1048517509358860717889927,69909257002875335211928843458953,2415424210763712664900197061250953437433021700610443,294817087559744044396636871868980779003093817762,576495772315336434556851234006440355,8507248038050211569595914662,65252272841234244872074148288936,38803245693227757678421519348375142498998697,8507248038050141200851737003,38803245693227757678420338630653635521321389,29856974723800044138110248872810926,4646863663891627600460940204167673256371,124710692467061365172,124710595710038120885,2407469768303454663346665884357339223562613545867715,21268923138627950267276329494016416511377334763762227656,93546855044312939084622027855993794791039600728522,11419244798079607619054818774003908577789778380,169727697506921505771493571249813424616511027589838822021590,38803181886794910097021160862064380637223384,20721069747036185172961045594690267210692234363556436444,69909260629505039838295317289439,4692071856823952525224060317288225380840,36348613544293647100473243922864617,575683031775436857495679791024786288369036478951999967752723153779394882454227839702710901248068323219947,11770787054780295238047349498125424816268768449398297074157,4722653366836945422578283156801408539119,581551882409561503310199201333887199127369499052505816674091920344508834683296539763274825558760437113461943012263140268284415]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 210557620638951574390669303982828127169270270604965516661859798859759782222849552393963857282378999638775222986659433669322717510924396242810089336365611779476959604732402138591095223605598289022652905018927264734321982748419306679686630286613057870177352348830652896663350818373100995527017715383898612901722880220251148215408665393524265373314784999398401429626215227673906250874048398536694310474580331543275925189710696917535932061877318330327024486531577812867126142964236159972267726253363317341838130180964023254674013945311000793859598682500161899380893532395676607247746443027628090177411728867532657487443254627293863056001267241898812298769158119840791080028213404862698289990515520042327368837437551294423639442373949765929457387032489213635301885199733030664056956759400703856006380075022363790805427452200734750386696421261934905193849793800333914441641734452871099392729000582681574281841397138890682240477527074872987078123304759897522687861669436245067213170551458687213416381896293394604669704562871796254062633558359715754755288896028004210085795379228733671022484080009945601169845287248970074253064771637869547004801532289535804112709834991887915566340358019190557964984594230062679765999702851799677024773722905727639762985792084879287076157103144407362625742491546060543131362828561074416371838041630957330982211043690211227381655757172125487282261238306346227823047037934234321705584506423036444141957780139534773999156402160284530438329035310525057891579386313570889965508387563175674076977057907721765596881102997928645860861891576288750611088021216278848656695683054560696038233088547312163852433370040335720766335193246970585148100720985236214085455766363056323505553011884051815357440474544115921197027512404929473202318653999893991638342727941012582447489353675906601494284625988125666252950183623302688814325187774391144764966014099559901293104008311352470261581768509122849561337084520772613951017348466487044478457437653363751732615074024216737161821287920710498726571396466555062829156393380603216035483286357416144534283801617187767807756339162047200586725225975833825112446000929452631822476605962149564675217060502329038335688591902245996456511757800430321822463294893324022157602759767254336951469332139709795432322559706890580934091343023530133999797252592355799022466693580144790952264416762029980145467566598399271776943997877072961891164662345511736933657968288533824900775057379939515429709578531998653664828417302001540693476182505641299154726570051480435006894480761901366572284205164276266758263321992977435352584145164054430576084812634135976679427376866214904744431493710647472657367157695604654134092672406421209582498677391951704781393439403568899567399732317283063874767833367656851638681561229873084290314906988496617650682621876173038406397519703909315718014960042860085117272755685722701788439090235968682343051274398832947038329604565039980985732299186839230019088161469626614003378306193291873537611863028785926504003052240210853947062712377996558356228564274603214051557129675903792811144566101743616843794948184888620234976811740571692463496735966867356497723752981715905867165261119957239371934781527783702707331920841982)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3442984308876380223987423580378045380753281784708700693654829499646343403987853247294577289,4722653366836945422578571457546304428789,572063841086713341127373912256607202075486796871708724206237500778228072272050850789919382449570517340985889278301458462251800,4686347399584424575672144131263559679178373205089806485117291469628160783900479539762294593894652475331538106822002213959887854562,174614260777410914321538759381673056275195375075145884817518854093315890459259593907802784010006117399760490534293049881215460446503044899404968467443,28208221132369735120749038749016915045168873693363731299931920688193966374540914117721308404724,231081291175555079907412001628569831816623357601747224462331086919671209412424148694794047028567029,130377464950117832519246769082961821145697893099896499508679199914260231057723846625162190241400542771123592191]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 10964102375279427471746630586309486889976941336868807522665107836693581845022846716764502918116227795396739235086958795884223073979319090604538280289031112373425091174652563608910828559776438717451916636349411956621474126817016837316962427885361415006285785698463625671516454415280814261245168608713165544536865596165986139263653386666317589573879171413774117413294252070656148105259375166802419464045103381217813416452451262183249603614127428458388262448902657021993193107423684724407278388081235797605124164003065307092449252357824832481640269642492879349221435939350527929825183606389452340647828755744623267079020333187698861703317562356339007672078954776105797642428125636273561617154296132815383473127998689486893336638537565296468546461851473577341876033956091690943328529674821852243563655566553440832296034733511419905548183614581808000921980264668621545771234944058133057128450833481789292122181837888013636171292809594142504862506060559563807774157447160460239957289730378917868785528317656788063329970075130595431711447059499376310984702508142794926879953383736850757523846864855562723424285802524626997696409648409961518282360138741106572198292883518434461219387430932584003706467519522450057890519745946505379743056666297079548344076752573731082766873616869104800295661020453409026863774694954759085995006706346766149917137245588108776109083113574286920817265283758630160693348264476535206543258864485675221185892285764999192651545556284727566225102205672183097015794944041414030817360766915566765063519642989751216967536875518756244108699031622810611470590217521424618987566410915460954512537238773663757289824208094028059676939554392106374608777528986485536927603549262133142255328308572906945128932177636381633660013695001747243477045977962754729637553796750836438750710317201035132739287431043655302604321924618710240736002856880783230773482010885869715275576372706519526169116170599393675945754033537438214123644999875245660823657257855664692952775042062727964176047117865442890470481429829972807458481631317977290652434885446944790694595410439926905049336370786515620229844947976765792937721551909091294025775462723899892002980645029933592728702786897899003647541274692839465448770298495977700348976121638955619187672166343714150360012644139256696234107700434877344432131666294510154044338903752459676591773272822867791038898128076736426585193363860293779171516965741781674645549748010529035360571450439941063150338201885886960134671783551788866825985106859332554322972482823831646392574402976413316292475803268039764417036646113393365794169450959508532984238102169416756364675397331957317984438226859241738783166602051911954343896061839337699717435682800461215716244105712346505026526668574671931682377825113079096877446525454127444049515071799354888985763441575241846883805187753)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [570911811031784087796875900380322926,570911811031785120832558426624695436,2513356830341779156663386094637692055063538621586574,570911811031785120832488057880517778,169727697506921728795279110168249886219935879345366831832218,70581019603985004606720223255717,70581019604872646338391249362090,6155043909875246690897866794857220037814776156944098761903,3971621166606895749334604192944,2918428407213271075427886747050593991695537,169727697506921907201240698413235018505682132589852917603510,2603980011265027247874289103612081844196470689733817,164259753417111612857012236798374419652290341398312613158075,10985694372761876091243558691152077667683736314083538345153,36347989610424589072672802137447618,2601949181111774373202805770340128565614942335940540915636468336827590,679528483933891786645136176378172136317916788346330311,5476898216344900457463124597960,309093609858375166040352508296323728160931578840828586981148393452231558583971734163753088611171386901433607629413578,5546280894216463989604055260363,679528484469175005624969197049721457440411370620984529,546977864433459540506284932137589971,7880733741073656192465738964,8073828113334821672463292539009338232570879189,25962445012733952466680137309920471,8073828112005269128414157296529625817811262680,65442650848543003074790019931356,11094079710884059941033519604734065462569824234974630256784061865188,1048517509090578805071077,311810386104683416773501146569926058254933204204,25962128087993308903481781278219503,8615847119681118952646286576,291119349327285688964126331932235635953,362234994718233369408034506071582579955,281811021314186371730580589602096258293,2463369306480567638752617739183175442492424250825987,2967429076082324603288062675563905038327044,11169735358344089784498317927185855170213503072472467623963143544080,8589250751613829999698681118,8609073221353686599731476619863157145401007398,8615833542823565050775149874,536331471165347834514038716812336441,281811994919366157803215762653060504890,64551335232726871148100455603517,37207964078810403788589497259983544288124245,123125231877737225558,212684349544309284904552044478621719909,167569943785380683807777684023012760687920379435114133822822,20721134053108227753959041679955852875081281247526362477,8451637450077722649916710262,69909260629505039908664060517752,58465819771589011213934436739999576838072644935035,34401264537855543946761527166770558,69907498015659915682935819312513,69235817621356081910089396624773,70580937397474190655024633322891,2221485593785732865226311513789399848197517,38433020481921093389480999546812918937984401,2221485593217756065636497792787388205637010,70580937397621764607614309735832,36348603640773332817431042313723289,271177359656683338692977124710313368986,4736714104946993145761260024629029117339,2221512845718262144488152022646254646074784,32453915510864815857366645963201953,1200343727941772671467634082155428746525711697241709990,7879800040531506121725287847,7879800040531506121725287851,29856974723795912049418941108755889,4736712157835671195200899325692905659826,6277775271348213886585531999461993245424056311780783955390,1436888499675966909145690687298421808172000657535770048,8507037007568299095548763585,13757311338027131986204800709333045023496250498891038498243,300739714525800978816940751025774007076557790661,20718713074575373658040483162416586802081787615861906902,364887933359519907732695522460077661655,271845137799605650004132390920220679640,36707051152872796061807221792361531576524254,4446990139331046305493632949727,20721134342616632616297048859440834884527705322764213740,578199712603116866558250497722916335,35981735964305178072572323040537730850332145,25962752021862662169265993644678642,300738980751405527113771234317211953005198417397,11169735358344089784498362528676918792648252894028038971583826599415,11390232969025131387570148007348383763589827848610725425123791314431]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 262240499459113419168851598838196852528363630711340251127205990613457076656786859082502678925833967930443283203433868615621417568938867236703376587896689196779807682828631772306332643778153297039327206849564568944782551404301633214784717429486481483632611412399862905974444937003618939102990549708029271836354687423024987784744717774137955655129531673845892699062113116432129270360320691477325699633714846867422406101949636109394062651334179929496009948706433801326383758227854428128289628485959514815980853462975161574421245505640772745916340913144060331264575053581561273003409998084992015854995442439001130738874866110239792170578221885555659652742019639938347646712600327125986883949190915256435424817467376368358522592217516232940008980166340951575700155262838569956208690794663005615092192067520674893589200921005965004801926117533510578930619546101710208967982437489219965907466326186812758474206792920311659341986218984525087410374612986970183553438531370057077980374693996012760244035427407042298898800068331859197566143132519178447961948336997712716261018712201266479568899376639114928279407170429103714153375187353601972287418309895811458892546024751515397194708800518352258542803125671648529235410250928824045499133293028850857557835929483408486782048039094329058606150812486301662338576614456813767256086747585432106319905454999691373832373873299773012989817786211501305700909114250885682265370048579659802200277111186689259087982802235909698996035545665997282486892061668551292631544772917520000489408537762301075744528190933523654487293207251994575098338523117574196893957225001267944584198273828306000644098356300031938162480623350970063942466230302467752105019222556077438399614283252538319983162976687127947541151513695327928432355406828486057806797658722430461801351718700939951940749291934124429641575147566025656341093107446685108525271537119662661579683764051079422350459517425110259878429456743348467674467105504022072819820962805005396584153904337540789213119481368635241224586918567720582652413077649375498222818019657929685478801974032770853301900297846014559742658277575368081311005335933890161198596275103644887947479803617216445557458622719087932286495217590106871318669043708889639042048483480165766978854265197084269150718430836052862121715591436569848787010487776086467957235345711128521299654786876053156456485060254664311507837527748815188958803941118367037401309701715868575261778197660927173959553720729915333656034023516406590006026996712616352510090876756471095339979528719996409516297172460907223804791715312276460652797612103633536895503778570979702523193538348450504350461432218244514921928948372083899907619403775405339080106432333475923586497578956607339733262629425797567449438334035713541562069963403813747958050129201949699940530984599344772128442632947491798155045262582000963179014274811346731609420724194004047958555565835558146741296423601771823086526064981740908200510319652936142472470785707460304706165780234837829967261008383976950926566969706566939200758272012150550551877198915554123096116818934809076616812352140325664662495456298056153831967205549496453510194676313157404462988224240945433766757207620457498411448)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4391782523769368449924198087377937341954,27720675867347480932954137489838901070498364489164326764942116462659477010,11419293828651481821852065663707273527567883795,175401428183101429339073570224939597342353245707796,673535961533122753066944327909690876789784651028504120,70581019603987148333339675500116,4736724327786591513478630894235364531803,69821924937819160162659292305871187145707001433078053059585479615438548911925629555477283691042654788136319611288955232129,8207177065542196180011818883,578198365717096877491844785788264324,8615837084598515163938791301,37212286064288032692953225855205248040279944,37212167762996348385307975029131271460724628,67232975694721861198062869913494,70507835061685995256786645402041749646182896864458984927926970845307072056509772422222933074122565365799292706106537779096,70971833086654736643990443378261040842351515874107986027888729948435469676090923574382947473540090132385431557320390844315,8451637450077652281172533156,559878120757253355600389289494290344,298875953875572919744783055061493464569290530740,8113157069529897900240591828798999856861402455237500124573824870021539444177766843335862677874793408045836287613181894,8634002338938487422327905390122773251847300258718965247715766373458912578844745596105495009931553386672748901360050131,570896480361783624690214555511234518,11246687603938542183511656550426797924300092446390790071186303852505,5467052735244370857320381161434,36711272118239452166819467100851403030110173,36348544258338844324355649970380767,3644650234838350151290476470240,71879655309419665469679639019127299417799737448327428005385706251151050594065388182577949113640966862938155075118754275302,546263251111705454418575948436496957441200770085840968695257826980520263508398798381693834189266515995373920867213998796414956,334986226591504511008185324701949403118,163707095806940261822754400739025303527345354153968,11196199251751279796010261777419312547416514549,34401264523347696187571032771796982,11419348265189152514096411162738996325908750329,37572784664259479384060043510837648703692794,96083385629345185888324265610025919639270135272574100754482253852450815]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1385077495694257267901047894148729283699354425961657327658486454084708820912401284225849951481566604154972385920987645170448179275912252872341968444651513072807572188526459103103295658156422996913935648591720991154586639914302631590318510136624543234490291468074988074919749821429042769108088761107764780173433215849911384741329770670493732107118753818125065272999940561014451428801251537846490779861595488190185521665740732184337363251235276562103369667388095435440334205520383713658790988111405673682964989454031383743138528480164122118060820691792642082407391864898848348984019631823484323948410762711340513321603919061778766487205662630308546593214107239038950664094235785855406870479501295060305747557442590810522561737207789256168015232431542160337246048440111631292298474915781954977390759306893175934569575139765080948408688592847093615918258894288153613592674103477943617901459665566092180686735438664289478418063374714505888143018336681119859251204412601830919501658678125784621754934506969893233030178073210819464650023076366167373031881319556521968738528057437524996268301386046281007400887214431437495112896294592830068352804669538822107425720240736773209755544462749010269662589852313260414026687503209736687592792015422836805250197254671661505434976556532779759827498545211862893206738991277515742465360183461094758825700614905577014243008716595723300729950770058937444415570569075825437023272563940056709700165459656246142014707598421806608788437647361117866623006919978994133103998151245505315942532364621468391385275921135748500418037783212414639123261725480174915593679682431416333891025723287301026421000660574945462969742564475363088820199730319594431607253969019793469367343183483528932264077569922233023969381834315627724677653563126278101742916704762699068429942738443774065835457830091206539099391165687160816139603591996986041958729762945910679219837032525240885286186055739591966191054048757971745792935266733825941772553328141526301011713296143249078397597191935291402133292809424267604001472407861047014318776035160835175475135535115361628587972391121856247553588412059130730109666370680012381253854895251394772419609241113049586483801636642535946541120772088281354746876682390194007440871501660799326860925901408715226964395964110699380457048903954811885566332823817962865215417859101759354214593656207017019502531674826049013715129690884275542383866024448708282689309247769316807574274389444408777563029251257379091766743538032487521799248756085147945644998924367537751578146299058021456183522402913752921799459017688608730338214785771066943114367409668224258342072477110817861187510328846951332887784089837232386338206866705603077092545618124379039845690358310347333874278728245241843834681088597212422678828157946469345401935310683058660070990282793462595274737109481220373810237269749435424106082104830405109097857957208780995421167267395357245892118897463179894925346945248961856511115175103317614323200467659790998003172740973723472068900806)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [297767842154857184857697456816582467702,69917103882853906500916520689888,11676239053018351575408070759905096653256353853646939880589082237226654723377567204478055809518970675834452943979109924142086426684661989,323754941557887284796288704631375482840897401407108820444563398443499461129382332378855382082168263868373285500034486859330132667074191592,583219160578518777564622763475344685449852120352272704884832248720218664246967104513790052389728568462638402944825938724102380,575849358916059037030560647376295975768089726799737258214105871823433444532243219504926376524916978021876724767616912089784557,24759336080185290489203024336613455898083500159682868618811622294225303105549652645306034526763274901374708800078269546360268631841022190,25168182862601569365137018978550458448657423425069485027719960531264412705113438977177016992789766907002637718481794271447881845257117935,24759352733128636790013121725823973646041905214624208677299944361738901855813939956851321210301844878481305041006539248004310392104919280,25440764037155768249903112795718977896998443990268569358813841423470751188420250509969625320345998221194519905012413789816999081131745522,24895634993934063081991119939802974496233212969753080813602723774085271722335202067474982032310675547023948013807714156366848129910284531,25077344675007964804628450891774975629821623309924910328673096323880431544363551548306529794989116438414138644209280700850231780317438196,25213626935813391096606449105753976480012931065053782464975875736226801410884813658930190616997947106956781617010455609212769518122803445,24895618340990716781181022550592456748274807914811740755114401706571672972070914755929695348772105569917351772879444454722806369646387446,19787841759713334762035962303061971589562368502645498103,25077328022064618503818353502564457881863218254983570270184774256366832794099264236761243111450546461307542403281010999206190020053541112,25486174804480897379752348144501460432437141520370186679093112493405942393663050568632225577477038466935471321684535724293803233469636857,71879655309419665445041352462168349704420530830295026904844961126084918990075530517792358275244183223626007497338819551482,581401256661882968530230341427487125084065031611303447827395374116467279983301159951233540946346857945960861742696882273100027,4671454717327538348845210344651403048955140893977610649809243203139428943704831611773234181034109176018964502101224444495126438140,4763388597459166841286353426699975016896007261495760871451210612370382378047257998102897223137632124265638393863187131527455678717,4736712157835671195938823138435496550692,25962752089563983969351706162405669,309093609858375166040352508296323728160931578840828586981148393452231558583971734163753088611170648977594478370070822,34401264525766285750619634541044007,3169280052007283877461758484777,281815889340086509986270030249280676138,8523184196511127949543370589841119338020513492020781178962161798259471486362409691260892386089689561432980260137312555,8577361955031170358460254269978816807002498133517671168130590701690309353798218355851587002190156320439089373623984428,622650858134099338091728540169574175288460051661201710,20185907669662948196797485226015639708694389285583954226,744729421650962622265929883117627630417877456458097159282017386163802841400,4671454800191533460110655907242715541161166470612505525168896163701407904594328132283825396538320536604907322006109195479176814918,35992595757355279197165471778961212500451656,44786086103598767442558443127087436,11585384217221006816955083378089109439581535116200815869969697403878362480520741284735857685558420671772473373785820867731667205788639597,1038482426398829167845742,536106215588545913548920349832356208,164259753417111880487732690648792179742565768198268945277297,4481356459508333922265401890693359706482,1392048081693768206844487444404406622103881243451770613427187447723271675335623966160510933680881197222687573836684004326134687834483,3169281252668782003083959247220,751348133529693199572493198198285393290756649229590901,1393962083348150193603015755314243567001975,1377628529735974857917716623284116271833464,68258453331946227227516059761073906496071897116870485023506528798487271539273723525458689750493538828251552453872102515067,126764632968600559996,69017936546041208619382311559549,3347538578714851589891679166847,4536115777825319220749055140225,362234994638950804198923845641690587523,26773998929514030035090420015407493,2923826401698247851761364888823406310564231,536331461253361498745646073495265672,34401264523347696187571032771797385,570245937177465709180180823325980633758795311203602525582148518820851224736241739025115239107874846069125008948763180199420305,27585225975720745908779091045032339,2627259828078297620558809510230756963171167366763694977012906519909140728721833814317208814673646178522145678572195027836126136773754696606101,40242806535669791162333527121764759,8533844848983805534306935193,71879655309419665445041352462168349704420530830295026904844961126084918990075530517779729554598927132946559285009089405338,4823762178032802836090252063202879492834010888118061288627231656713730408244938031497043570999128045438963636650145127346571682205,583287600298283481161971270955290510929452383038874609216895015063290560415799433556967244998102915749896240949356846173495715,71879655310622155981476165926017724519834856523145495884196465700859060582311243999985397279532275542693271372711732552104,40891873363220322565889516012085673,64551337650578510377358805017003,71879655309419665445041352462168349704420530830295026904844961126084918990075530517779729067741846721684495664406717374903,71879655309419665445041352462168349704420530830295026904844961126084918990806370561221992251761793108004829704487096656316,65450342038150913602208131031486,4823762012748654050936061735663876583188005350857644557889822199745508484743447985012151142401389151657536324246086301395986784709,90919815352679563981824658398711128883441218370508608705640008988762573,27475668578666269973764182022982915149072728516168269089791049262708529322629610115297055973840,169927083291415024063472269325464259966250362446363253178154183090861912377674424065342773999733059560500059318728365239361970644,35988370805602501830605316021668694835962327,69691375926674459633988532281819,64551337650578510377358805017053,35988370805602501830605316021668694835962337,20188286995131382403661103659680911905035657728288203239,4717485366667383902322753951520462173188113550470984438709341720215913525196174895388150353704392808154571488912750017529140847082,4823762260674915400263176590102138424794565577765725443327137301890635104498160895146346459255570249842043903199372063308882485740,588838146411231291175436669215510984953324085640561025157724517350174682491300543496522418922469116459053116951327892150788590,4762839094513625028295604049603482091133306115895751334931501411889149315033002137439756652396162444983508024013921590368735961583,68470278517258043947761271680383123089094605976610964561597521588243676736236006057806459936553858082896523853031494754804,313496019316770187182769686513760768330551483243079323589086823999178804725767880519682001403774040931824976436363718003866458922667844087,581550966646875081539980269044256380874117769893008769893633408259947891756893394146507575823995136601312926310732683301462527]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 224127006415906296091355959221337102962124231908293435438871809574693104692860058017087109920530225234480325368707772940575093601520647910073979672844028435078921396305799705036540114671527124056972840061787883316675712319134215847390559961403200463936318879618482754180227848984120955885438353662571619669630177480188827472771126408661536059222061240089661987644409629005592384155318764626984297235956152668018703226947090321417262481300345689088843691148536712322607608911994624468591100205218921113118808532247493058039240414838787731515982332206711045674295688323666087828418892456409020421658836110019618554185973393568250402495994580728588003398076018758366358843559819777287120120268958533917383993927644373666824940436973665482465880803530428326111474375924435970106839054126004079731607059224591205027381674365449395199606745506639473553281278201749731457754960971958743747214904725923747474932280965805403644488449825121916658743179653080531355440732325851131001080032784928898513619061912653906895345222474623767757191352900155008255677821697553704809542334942673297084121973875993672981540342325927081229512914394542034038079888654916856898092661012984844268505916889034348238117830417537207785928225854478593236728756950642962450683340580033551115188349006567772479207270353091938010903292970415271812497914409802179652891550653453505912021133484989178626694315911566657350422480105683877073244947050824355548867127776729656278855060639678578888721307387408748859004891093333450425213595807938927726915000066734996926811473670346645525370364130594787480410011514269645954359394437751112027857180432655700761587527794111502192398522558640862827769524615154262807048378627788233546258718920251470493429372509120786092008941917546417939471293643715908250491430546541547550707575337388520761319589982143056636240499143495567446117368238249872078459238744627359908059117395040070761758193546379596435204329673915375011323847700416247862745602115119282429689377065510605353915885544953483091982040911877363863679587109949802135144164418879211436571835202451139321868572438282328091697053186602618556603735726756916142146681315248058061247603352922781873278050182304264634158764939647445100695338859695053322826879254929826153242187725283874480967881413018733195151581431782029845707370641162094864644372443146435408313161774654574937778558271363204637425708480173528668300393938883542599765632290413353755935152447607515817585086834180000767389780163309676796236976696022378277832126015391384223847970974077551781145388153327248471752493750337647068586356266150859304014031357440259194162098598170846997529870511946598371254000499767393578344807750052614003181019596433270831782100328338762372220174856161726047150749494533604804542453256226732149839648605109572787051870532332185880736889295693519664055678960066850141033775417766913271899510217555140491680795903820695524882188954504242290301416204774955086803239556821163907764637866136707331417532936123147453999074643416994664156375678875479474151115759367300251314560305990335645040607377908612091210825748297668477445699603358188593315094583363979404450985105729730383660)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [20836505516815931154654116384112332415319669125329367464681006015485527635261446513288628382161245748651007054147242196139129623679772378188063238,71193745187807467964431489682048911798077651410189539170511749111354817412959450200913242315238976082494485971614778368519,11419359154224650595211998170717375572495049227,18198584218169183142734735160084068480653730316,2464390502335373828571912067832142566528269647192593,297767842768886324380384621056123445778,69691375927707477293315879182871,1041729053478947349439003,71887843542439751813947872889397363745691005772495338414914268253186396351215865305782940852845196588570879651995669602844,4823762508560804469893187837117282066135977545782801923282432841463053208876857207735146190380870896713160373086863692316853510689,379773598976148625906591823590935643909558411739776994112887095890547512777040524832141031657868270328269097236261288105765610021,71887704404105370795943154529037010113554756584666039583805722060775312608510859706257969296217484026212523053590578831913,319628721052336953207674885304762844698910315835177647436156518339241478169811105357450512348643134256511768921224554761048486257478443562,4823762012587246193975116565019338961549808937123569336935451512564394312741755604338641810922321066803754325381411664773869838894,588902258833985667702764220083703372232516427867201327320809246775134555199868523754601356309011525908298352987961790329627188,379773598976148625906591823590935643909558411739762172725464719417533295690959412779935813099831068336072046665508275225171698229,6039699500857969000269993772631195531656889401581654195770849745445433,362234426345247027546482342635132527163,11419370053895838861995490939502923023604163136,90195381303095714107065505057322398806740537343148157798818373,536169201977744753697307217272873542,71879655309419665445041352462168349704420530830295026904844961126084918990075530517782389065275796354579228944386716967498,18198633232124003487654195367157843932352356939,4823762508560814322499067823957050158736997853888949435558382053328821227646249260647600978287673462386478645149500091303890887246,4823762012667948890842419657777563896139684477348594596982022489338856460222358965917757331401290669525093354704148257107412623954,1631361387635002802742304345586505555779840617553240659,297767842154853557047112851809169810004,169926009055270979819724435471011882309258108769734121825617849912099651196221510937626265582424347953283766559806327146013631063,560974005885931811790247374682944656763059433567746918993814448757187699298472000704684796842243166633007586926126658043880024,20743052159596560554623081392248508071168891802450174574521223223809985131804801126885998682152971369178446720122164124688985,3022379892600743467920290964964366116397136522559984156928067724565196957837993137484188138423095272251123849744853816467929390228058,559173249695303493447811565116999869788215358286719132378700202616108053651200552312434821853271458329336101811853497943040603,3066742607706676505673545591910655455652119515765997222130795397855030898762883147452827728920761505500682109120236273617192976753244,575782280912390103115491131604603931207969736629202155237051316856154220731197810130323335250487374118328124508147129451127389,25213610293024608386321115792242821942251884958110833830597693284971925449024250850192452220833166238222390907155466410592494943920562782,24941045771413755802365119364284820241869269447853089557992134460279185715981726628945130576815504901137104961553116593867419468309832287,25122755452487657525002450316256821375457679788024919073062507010074345538010076109776678339493945792527295591954683138350803118716985952,24759336090339854079727788412312819108280859107681260042921761910484025893953377148113582814137064009746914331151550049384035817902678625,564775319792401811881901167946555465524435978904709613744405507204330208283795355022041631331523399533802933511192914799207010,559173249695303493447811559922112520366313328413754740689091306856948696484969274357767965405311864878490896744317383669293667,3000198535047776949043663651491221446769645025956977624326703887920279987375548132499868343174262155626344720057162587893297596965476,374358228479818909383977733387531183551284120576918780977084876486645363449151550234935863087908920722600579456599283873943233125,368942857983489192861363643184126723193009829414090210616127410028771648293424799742141131634023975101326162818443305403308679782,588838136294765899325778761010688042428120641329425133027964098605146688331463103232371723597816169883415947207100861337674343,4626100989410687594201365315535548898316348455890878471423572244061212994938818565527978241706168538656707745809865590112126083689,310488127422570156375380104543452447881097631533881536968505012845128606924723500963167921732909173883388271804186015565099081556633428586,2543510653764886932400456455192599698991507113265419905427522463311436197940791462695587023028269990099402249719070008400111276980820804477547,68478218025114015576517764596171504973802921527046359432497946897901708236653072089856502669786780646973181153411212616300,149240115787197579546783224530500011431300201026140640709308043715931962688794695639151886482078012381163950941872129818150169411022332469869,39516258408436832758624652098506419473206732025203623884933468943919218933933213319614778569601353167693853945334304813962048265364086,2967432401262328458466435182585465026749048,588838136294765899325778762377719745417503094062239024976477451950877582639717587530569581261638423260666620864571666113602179,93547390278529262372814498342255654160075656241805,40242836246231324685605837454221966,297767842768954025997260549959668114063,32453598597003619371112797466501776,4823762425928818223717992954967636654640617875338364065023229642747721818345525356108682750139022157422068039200598588175971099549,323717571511687900547299035435269092302095513073131220198256951631205503121746278451993623814705114028854445317543677582453420501109941163,39516440500435247665190779638786956730417100542964034487901247536991912716097338952910502905818793417810506773124161502091134950810578,39516440500435177056795675699880208326377241085608095785008474862911483752755558544577088382817377763445378019355333176613776320996308,323718591857520191685282450404709587419381171449857776270939663470747186364096805906224973428222970508883469504271518741612410113982833626,588838196845802529345060661100718351486579893714296670434039425683169167788147941326113187309325635779539722749137837870916575,39516440500435035837540287147018527429160674599930717974633883909056697888478059533196427056559156021014553935084058693874325326504942,2651905293832021153121269947893638687048133180922279161753533330923400012871418981185555812585716880675961579136501194618413961189328035095551]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 57176800647830613053747526191152657068108738405824142690361737788078203387292619154361052658454927022204882806395371408028989001479113976921733940550595542221929958872419450920588792756621774194205110777382488293213716313949448093303631089267529798342345447014027821296963466809874557329374697673401596331334791308195000479265362937393122388490204072822665996828084149987455271456021472191614632892773528965620424988220980820932010803853738489105172903749668849509699534496430794712601641808047825671121547829788860341246988553617312618371628534375231109371285776552773195605693044954474419942746542041537803579366440364202257104891132335846754271823452676212732592978637537255545005704819992186782968435909665782419968707994762460555537383905849850782217205812765296424143259865146294405526252017642035522530630605130477726061201461198182217230596368699953233068765081998765803111671915349213130820368458472716511400151187071654370713399629993761998649361632162394002964621957471669235760592543077918358060099865129353158520639004171477647552458660944542025429426863094590230565639475752325733988941706168083460260590234359712767294089951856204779889841553381919039869948869367108214645227280502833182418342429140547332758731474050612168948095493160916006039283229925925109840481885550409050406501889566536719223169899571094391917109854087939076488555032758354339481135655195276470972480876909526712174753256277950893810789770303784002350956343937149278239146438782623959678325805727598596628884476585777781313792456036215886670922859152095839011597626327217296878198755474303643233883848059799718682363477614648385960937480550478007020310575886898779283532382887788051580248341835189100823212686655502322775488839806361539649407172957013065411101264812759615452532829920084332625454142925345401508233865170040805009136372823004562265855496365570705725794172129357749916756547634124458124418383896880469092469074078559599341908964880584062261150395068268261860089377146969561422496702640141807223768242013310564539186161430162594715635359292287063823049827337419016731157588601353424958450740923417244874159899117418295777651953156444596956221501071319335853432583747712526579200209627669544868278586079300240430618428500253416787484565123934718549623168227514603153329609881862919486223933263822124380892638312794211004810377748678933746145871980076405229211734387309570110349401821119310119992365825722160130379842243895489196923526838053257587956423501192090753586482822227167453187891596271232553815418972126138900960813104938450592037431261534660953141296867683177969652506922923266843015943757592622769155804837691396985850822424079634495122893073598787991274084914796921537323203479220428880259041441992147818120197652461100818632510647892328147607709866336894080088514424614080575538365819761768769477558568205182975426759139385462488070768645540472582740784632909477144145301167432047808949342538759460930748443784774659587641410861277462674278424212645902631812898936676246059093581090017698902135057487485843575921740379150)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [24621416663920423534979999540724736159853159778,588838136294765899325778759370083120778612988561776860404489921544887656366698746001651548498958418256647568685441510501623167,40891863462119040783928672781084033,90195601982453598795061108659294308451262978441581752237532556,588838136294765899325778759370083120778612988561776860404489921544887656390644719757052695585319508193994986995916264148411829,39516391762100710089346972173068380967377126616920226996039904078067841768758911785361997239467071829190455493354852329007330801853880,93547390251306673019228558992790904973267954967996,300426055094281035035912200494736582077,4823762178032802836090252063202879492834010888118061288627231656713730408171372255936306489648231134986107948103643006976984720893,11419370053895514313731271127115081308867700223]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 28335995352841905053480773038873534264735900524175265839519970060838564889930588617998220579858343103290773533603376683733629222330689722906500248676710280191075980142394147772597886124522425374564326416795946645751239963304112214548459173634768655342377877673836888068353292874160600152500029146156832157721909060215272306860181049732585365290948238160159940315380626167066290160753641073722771522103151872141072240917265771319972875809829478355006613833897240994141637183683443131023631581143182299225885534164936619782254238136507857208769777881665305412898848526935069350626190322964158051038731017200991363219498820713088743724461437126666732423566113569794345247808971116596640284952472401621802831879856684785204630196102628971654800706808007147700364156006418663691644287595638704529638291559806459736903378774878925302944152227586429050930436394200601078401334688564235298103242834919816034111613231159101700511392898439051057112986262365489630237626021664632477345123532901024476919437677812997776559377751054689285667903647198796186058947034140557421235604316530488074251203590715084816464690462050732117758975419191212052697841862096876022175230911727425707086075592630118038784899708287999206978845222765537650781459818419097914706613541495763516798421086193042236215745248188647223972095523625812890912868954395614141520776701049306518591253814478500642631650431815852316635252851542549374746110719409152445609002206155208992561987090544526993383651050711614357350925952294811484896528189177609474809372028478403286303073968847523711200012312561926944001509355816152222000639947193190052709222367614394235019328933897019227968207267186857737156974076732405170271220444578255293257647489315865813212511197566254756203825802106228486091761034004486960712864977340359920202211611580518626553701791637943593034948038872526515925219883842386109663716411735395564028312157288950031294202761914665546921680737251448584397180895760084452352811104878088307433994846677921103729021985110339247726278254395622908103700924086876661063534629880049794346254559381688901258562505471731982539971683489559014879275311777434366687896448487931240475924388494068315562124439065247634380531012754535914977967400239003993147168283224172040687519668141525516906473163345828701793912526932537279439235074257604707700642736366396688353113328887611710383115679136542592813030282543365180879457784717905109115438915379049100210274683456854280526622893156118809789179458637821157351943525248336432742974873582222166787107216287263319915639732619607061627827733763360531638113958905875494635248801957998626237181957117985090070938562319029169229512440512399891965018160119790125252537044664401528573734111303602430862667628602776469018099516925168688408424890551207824590614616203571058857458233834177256601426310017035075153072221195265)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [71879655309419665445041352462168349704420530830295026904844961126084918990075530517779729067761675523420770857079900579387,4671454717539370922334114264233560922688314159466427510084752641683591470813408070027660024648156685186212646685954849478260401733,570245937173771771099268840899829473749406847409376300025542383195731072229593702609037375613054758607729548107437558825330255,4671454965465642123064655303131387977218101138810755050403954219459412010197314757779754961861380547557255625222098137158835611224,4671455213351541043196215648766334287801598050352547931272467892765298728219661801265395641815149196897595974357528599362827036250,921533980321584991876333529539630985270721203238913887123337750110,69610099752657686901766215930154965057300640552902380374211716698697640653026575025516590960579167250506433221511753082463,69610099754912287781229095828928866430218404099183035621163703774576639985697495689626615066304318288955811176422410659424,3061197268318434875954388855293512925032131134641549105247164826203166192151040818589817379296809154177629691399983364042977831921251,40242836246231324685605844165338724,297767842768886324380384625457659651685,570245937198398024972015390407503873811996606037551137069583287363198755607252759436582437478866636447544421516015581964379755,40973002933926670769069576936236652,38268728984261210464314278267788072772098196238165204462411749744723981434265038456596053729841590244292445123196396476183601442039410,2967419103708201272163370914368746516751987,366235172735324334600056598082424493013872683832668514741937488563327682172520868469641156628062901294590429213988809727694448245,4762839094584244505213785692299164584472791637225836906380845310724988017270930414963527887402301270374645979224771044591488050809,51426750313324608480709747185511757982017811306675919578211968,1393950781015517679604295926526328203159169,536106255201414701339215709775963780,212686864563100137416446630164515628678,588838166586293383821188548596452444432930368379605156656144690172196668029560655744369940244656611201861457473816736527656583,38803245693227757678422256947869334532695792,297767599320549960002950986585595094948,309093609858375166039885240761358821008224317296042433576696013607689721803865733788466981301921514280315131908958148,69691372300930018442830211557317,587020232406450583170420241348835438947642374867769773008931250543286802559874159836896613693774411800552048521150549681350598,169927744347383814312071221240772292737288698577780145064196686820605285817897651345447026414766291109136797531053770615755483079,8589247504806682855256205256,587020242497058107528318902118420864593795972762409251804691733163170066556421221235742081064316459813513398245493028371408841,170604913767240975713114357913739618997155953941404948001829334145091521486583761192034221737041214587749965483776689825141336010,69691375925493147428529279969228,38313243082525698025324901408893797280098253,38313243082525767351176026633343068502337486,38313243082525767351176027209803820805760975,171958839053606102251165468738110383418543358184186550919751642613082606919765609295886034933480344998047674058282193444797523920,21238955109477374686988434758601485212600101315854391488268146429191056803311954370883028318975542052773137890786202961946577,4565710882679937472811526520998839758430283779664771946920490236643809399853406661332912356460285701981951999853692092827763320786,1425322150026654245044930512683727618805707257525261215892221952786456875412300684139656609020431297801472030804672462545132797929427,39394261618982304765865821842662846998043895122893543304970175710706684632823938035550936946893253137889947088846049124307038906722260,2532114553263832932810438816155564371576738444341023152894297747539097610809996967387968092434911883897983820412095670229,20991069220407744675741419615360661740724462974243457792211202209460107807329899173077377203179768276145231370525655968098262,1425322149944022248946149437814738205301610877546710630521686800375875776003073531997719795974900536103457117941297535845322897598423,570911791224741243513593725497485274,319674165115393963422363126378049608551945180226736506392064027739151565084461912771407730253317742581280865132212480842655236530982987743,1393956766030548562751304224909013226366944,171958839053580244383673709489034540980014800685002406233794168499897203231263197246900220293059987607390974807681103089096566753,20743001725028629169689688034472258237835568532735635755275311189735469349180528181004601527661335252670511175176311376291811,205433698426948936505544697859690615825180565716200368219995375947664031479176170703575724645331342289782702120506957996916444317080833075183,374358393985911812076268858424723203410131569020536035980477023939668592680009142852004672012870085062052299127801590419145467893,4391782442649632343162457560351296825335,2459494093611427499503868617168004891808416461509806411615499375124476773477906782881161697227258868874967878749128295248173962417400180746239]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 98439120745352915628518617988012879523687460887064402094613889508003098254249243156092508584696215374887621434295048410273021134700663800854323834877170785915723892899141867941946466238136845857701834516585967686802882191733511938950099281161852003778212364283099140076850857126973271879149309655407532967741116668669703002036397265495376478139715802499457028261892121354956728246791528005537168689784071316035176327943758388592784693453446781903324744758240807124970827977216982754508093322882794673196234533660752867924838170394252915347613602995181997609017288935453116167680947880062196713344659795343026421132681433064250584539393255116385570175898380258690148521377381045728787811714487835706596649081641829796470207381899045821275768969144843201775418323889566906714576470380612911555768595551617954664991703686854212626086339363981553396772190305399274281595136784793266782161310399973029654795484378221297981740446877419484877795401090773999735382816133891414787227423033730924131678777549808986706488830866780620407869681060630645175966191918665436492994169615476271393836374073886012222220325152106525699077235987075990203059231470964247417921824672078644585356485729205566052011113608566279246751814188061154104139092316723312491364351937508067475089818830497226288397537188059820117991354035403315253666010679033331128441384267422719124447208263681575969154694169944752738335586046596878639642049728311994207749702512191941979404236074753075574926611418279407513917735569367372593305818321824383309877382647933237007283858449279134541831974678137537284933641855308252377802151596948415913290648575100534986629523325211656835654399170453362274028737637863476571987005388047116863831614273697239405629433892573652543210405243310952246321760318422360124177888754250749313440468739783666210148794587960331985844259809079831057684459247211766737078286818982233090613530680557467859789044795099126179831074677827317452223011066961956064785229444638673497659781494383603549371501834436501248601196635628382890988643181636861931505751701707112451247314753650328281936387226759896951489736872091541362265880631803480615939822089456051866506491445192295930234348068314048018764777070423671679685121493079167614746748779502439711046198771409983539971050726766188224428479394418858649297691283555939159326158622265099855961739084387659966895690025169195680997840122998004260059905115115722530650816219629531467867463783401908670217519686801556700675503517053861090577105468314770554185725517570313372357506273754774154209848091380916473944472324650537180358623527762985648900821620189344729581166006984951242814506107701482947620032155819736030085039430866717352404842093369987787710449727854765184916117196564396694593950080255629928567518064851578490148367430185505582793976848284473332203886992267786574194119891160935952170079932453404708487881303545029276824232419901262008786046961113316634668246134601635937171671239696184598181723274360024555051656907295092777202161363769716700121158)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [265859879558094800544812337309084133387,3066848886335855077492340212256553632156300046724908481562012987003685126436131203530351970187225812501211052365177233349885837813776,36348613544293647100473241506719911,309096014802713981055961769550239791452238579631472552843542205510143751319579707933101514352762630936997578932332716,2532104702762283834190635746395539335673287174406205536532630760465746549379554093085315238868348162669073618755098093743,69610099752657686901766215930154965057300640552902380374211716698697640653026575025516590960579167250506433221511753083056,66654634071728186345659453512568505364956516765117144953101673834334702317400828413021306048214076291312103687221986568369,271180036964455537027206124799605352628,4565178071326978283321956789547157943310804178161752205776831495176114154547123361175914917224374321798929690634342290868152674505,546200026307794864693380222001969388709680886510580721760630074249688482831956664195926840437912775208891504216561003742210254,45036969968687645612959429099624844139771586253108219947717451250933048479346932904250692376196633668079446704641819352869073,4722653366777495269352516043917138962650,69610099753709833978848893216249452364662263541166686156122644000774507008273004668767935543250904401782809600470059952349,575864912933115138063106670525782427650538045842747527433502802123031204832761405876096545767604216368748946818228280509966572,1392033866180779866681378802932774104366774433391361247020248325756907894733986519425067572449055665589214305929156689248189268732156,66871773736002142274686894291989279931933555173631,575864912923264636514008050722712667625502142391477592615886440456044131481697052429947581308914242435362285341987311647303937,4717485366536251560520478076517908390887264638227274477371627019777044613778221932010654002714183450702136289552093198397854558468,581401256661882968530230341427487125084065031611303447827395374116467279983298602234143435054515083410459050485531990076532997,3077833288301154492293594591643322535542140651863396579618607450551245529193781312523187656607787669777244720408479820061192296179977,309093609858375166040085509916833614400632201127557392966823055386936976987728353962775311145448068908841608109205855,368942858124720762128735163459057392202729669415517770629400816376634210721884423494135406538424805907254235980624625156891978087,2459866234949540064772555403366685130989178502417462599803188500765306308546748645115893717694833520683906983486204814988402513977577031444845,313532524292054199332826922474268071796343160015354877237203573873158730559423713678120616562015188400846136432049649360948869714363394433,167102995180232298413995414670433522644355770857489480169504679799988300893946486812258694896532891921491530667714358411077653361573562001795,4446932103659464068747053377925,69610099752657686901766215930154965057300640552902380374211716698697640653026575025516590960579167250506433221511753083270,546200026307794864693380222001969388709680886510580721760630074249688482831956664196030294917438713103737543971966153100732807,11403541431752948667853855153625285462972616158342031335589874284600764716605966678993216679863040068656934089499684090499463352235960712,1392033866180779866681378802932774104366774433391361247020248325756907894733986444593625979404356880797873884967597721070114105829769,1392033866180779866681378802932774104366774433391361247020248325824337380885727497386167591891694584839718201455287121148706224712074,557172470067362913604886657863780003992849938021692652981827756425256737601243629315037798867166349113050497864565247839414667,581483888667832251154197950644060981489079485647943917797422316882863654058270052315610654056341796289953472120440979055552908,11403541431752948667853855153625285462972616158342031335589874284600629916872630925794242613902943716918266808586071021333659661178612109,71666098902067992783560969521473780523099468269815976497428722244980652490516321878764554215929268004573330151323220421006,553554273960586380356720280077407185187897088643392731000132615811644384915963923914936849141166074548560469076386683033856399,37402302197071211867192402114733756260496632957046389928303844574758008468500449528062249702213298739860611551113257408077752944404880,368942857983489192861363643184126723193008834464030904327791037079724920576458002584760176557429764147069039179365905988700973457,3022379892600743467920290964964366116397128373421493069394751333257128507598403497507149494893680832449837854746312828553745299253650,68934276542226785334965070290743936431491485291326292430445451205631250262793537577358493834185706700515279460576018934163,11403541431752948667853855153625285462972616158342031335589874285153025773731309270299771817332850049693600996578014074876827107204376980,3072287947094918135392702420278941623058984240778257767747819965708191691138904758721869034203555344855590896543618092846666834094485,374358228550433464057941435026679473491671181835103268908053798301835244043568529516852084905201460757875206492661318711530072471,368942858054103747535327344823275013133396890672259877159673955370947311801760666971852134893279313144403739283752327360301607321,379096925812300565379845866795215723005389163081819788942806512585736820083232678106821682797457576617694433025638598620829821341,375712319252094492553212060418087935281467731105042669100069110753931862432102764016196714040006234359274766020070479026312030623,3061197268318434875954388763542369288245238492476754501447138047385733205907682256229709136579138786543201331699772478559350937463200,3111105322812609543426800218856944794907094359833519199800206679836796389448183517444428675889013298948954373497077742852272472304033,557337754233387648308597993377656728026337307393260229764957612613601562022862254158065929213880600435339203760565034716080546,2532094851959809360203934779666473363547084307756016297902913370054989185692662552901131520061159199271237975719328983459,68934276542226785334965069656602414285263210160349193835522490297530742796212571030157949834190639140597651888855301859748,66674807898900740319016140381099778895224717591623623261795663360557676126947834984866979360038905407138015166331250387365,1392033866180779866681378802932774104366774433391361247020248325824343966519616433632858901474813622777602944426191113727017075452326,45698025937477894211911344407657615179599990936072501167002100046207454270583244250075881586636348952927037916666842711173543,70981920000241013630668786812526677607485594050756742167962427209162584465233738071209266912247629214986421072877938911656,581483949193009811227918223096241094254423335475761025520032666775967601227666553112787098663660749821723097513783500659075497,45036969968687645612959429099624844139771586267929607370093924265150134560458985109469250413398625865130017457654699946781098,4763516511789146224080655182224210514410201092499620460016524705218591949760095798352464620800889858079854021616661365191434414507,553554273960586380356720282811470591166661994109020514897159322503106173532479469447150107154418619931926439922736044364114348,581483949193011013681720603298853773668488891616319041869497707835741403360643977603807957343183803235610270515359453009783213,1392033866180779866681378802932774104366774433391361247020248325824337382492714593484952749446408405650640206141981809339515459971502,37901382742012958541916516667901908774536969672719611334640215342049856758877808635558444986321685770638449486946164264144021225580975,173989520115619398047256422739870121514726307418897133223104927969583833096984934868778298750358014802747424457821896704780249520,169926009055270979819504248404879651411959769701093902224151406960979086366028050686129781667623110125190587694500705478784428465,1414231471828736183710337326426893242136417860864357406000350524060856499478802178149938730587431745677242927135312388665959306602930,11403541431752948667853855153625285462972616158342031335589874284600589473661219350696043943084907427788498237067164456314391053029452211,310488127422570156375380104543452436681006855558919056235520093857060747916980247576260841468147642708541910640205673551084708048561875381,169926009055270979819504248404879651411959769701093902224151406959333180025155922588697412740366340408286432370327366651625974198,4474470615513455531568170778640133232309705822294677272663081568253448051359388993093032644194956425652371614004671071264369125815,46359081906268142810863259715690386219428395619036782386286748841481860061819555595901070797076064237774629128691866069477816,46359081906268142810863259715690386219428395633858169808663221855698946142931607801119628834278056434825199881704746663389625,38268557045338848717785620655767099232266377791528632575165560428819532000677307874500865520021880699702704322224411436756684157069754,169926009055270979819504248404879651411959769701093902224151406960978684190152282395772411114939082692354962568834121699579505083,306363914324464485146406666403596844004164467322890290931085955865018985736513686247942022777690916885558246778812164141230466714115877309,373681307167777694818650972112105626006498839413666320977433830186814600582254807467110459654940002703031005780333436577603758526,1392033866180779866681378802932774104366774433391361247020248325824337380885727497386167591859025483367636512030056070914315005307327,25077355765008415100774499250450514627097070131545326732035297224385961634237033739537323401566809408371617754468267172527713959649847745,25077328036957631248367181982426155980476229452972570816862553385793747702110910025624085437109738999892010432388491834006694759256664514,93547211807232133047320302300735418695891179841993,2543520910690811961031307697987028507048336348302136991686716675009914526164673069258914173921764523404189147459965380512290657492419800574410,37148398487839732759611412945238758654410384842269744270689928239260961191655369026442553293178212821550449646011238739758482251164108,38645640122664972783783756402834705538148471916357832518628368546013554412383753575830491728482055904110060968332592199360948564240846,319711024986307605383800192841383758347458013389094109985703556250503246727270045792840036023738017622918292620752761287235994147138677201,4671454717377972916776595278048588513973344498168598944012268430133171218440909470260518216837010665174869310130846283020569258450,93418447442726185885795318931239925660249284383839875959144452490596283975567684874581730467026177550067434411953471545541829770575270226401,313496019316092191563973567420072224988781662953625538363782952321784390509349201424776159735228029446017511639109157013349753218618468835,4671454717458675613643898370806813448563220038393624204058839406907633365921512831839633737315980267896208339453582875354112043492,313496984211916776702502812747104342027235911506922917378403510917802133206393838560460102997001810177596783079235198043352960863347780076,173989520337533962126025150972491883951950917648329506040767580524966378329761438790382091241924454982578514837581593376580545006,780530556026440784708371698995395033613866189529675928686404621925877404657831142037839829137008665413809214691513586641151474382343017014077943,581468334650776150121651927494574529606631166604933648578025386583265893757751865944440484813654557943081250069829610635373048,10000653009450067488450919322270288235181426378082488395886093163433945037559470929337935381005020802757437949,203956035328194851039927957527653264575658041758872825676303689087374418227570280929704846983564778399906967309865228159727942171334554003966,40242836246230734425824275767732735]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 475258450234744842425286637405245746234533829941127372199198786736310123108711834741415098340546980193004250446589377331970339858663631714928670277264775366802302845141438577470525392753800005908154740140055413810088028926737852187513270421077071641973819005531461270488452373664514273745529722787400023322810270550692340905925500030113567625302953135392771115114286950132853779966317999940893574407634332951155233228601227247908338892470151639245254749046059550788824363562126853344324854589926582165832678968222111469875645282458601227240695871004627049994754139624301709183076220598054942702302323469355784148110220037268084285529329197976005353703563105884658881394812642954849910474194280912045012184815811835544986084918747852676715563376303804855441706452564012424503190072666583617029242990456919509866913650017334434530530098287629763663550077073952506227299868370102134241037840793306713627115875353509445177084338366041489790488440717951685097510130823565321333108289589781691456337328099414797814515117269061050871458167009049751244184487322818556355112678454074995010038801644882669562229567892885747444921970457491224855294006091342706156746494939012394047598436587432827503289814315518938801459710143145490538409250917041080893275550673371693566854759865425251137840789301876567800478830267682449662331798854629651072420577587767787635482922303168468527001935247200236706552887228406211273997064273573645587284669108189455392305384147876229297259955597497878089607213202983584392310958333268638039416498546627999641541877470692297110408671287163131189053797642452037119961006947540780775449433829763419320753873545526971238163243124542757992647524648866896906421588616673987196680443055573451979002924078594318797153047466110239251671506628674865895110782922270715152615121946634601521324240606075000174233082638217590120102466497940073471444217179302733584559430894038443597359598607584633269675092956617070598902958454026265564624583527259618944697999377580932110536777720872607942223442866472241897830495812403736527448229022691371947784856093461707210725302594205381878641105249439281454765792747718609116069839986809225940625405038170066939242607595091972539282147889442640481640451496574529318625578977610042285313911048910525994375898382635236225025981873411119309282256377082688309596831451046468862826957804327279646053535889476307288240145701187142050426341551168775224443258673989895824508397492770845202038154174503252580598016917262162421634401585766816412255048438339164619026760700416527636722666220344080039395953228119939492758650208671383088573521844005650923324304346079549630800821586039288272076102934395165025225965132215352988226916388386854859131818602120921933395622265197669669498221743167588701522497953230029250586208187657611167018959897755300145287029600447678757299432871992184291199686399753986786548535048499440612207920706967929026523379109961399698980752661682893751571387479023311928170299937786222571994199773213666019043799803592270910339983924322164606245472632768350382207371190045944911826204870623579575932943321436109815688954072826600316597229479661542930152724065000859591194571151285675708236810311205328295091490705444729551077874688590816)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [32453598597003619371112797466503680,329669314529127012266628415243154860545,1425322150522446221637616961897664099830285537396564728115432867249943471868129556477933035646786274463539881261579210195216663423490,8136552010709007122272882508858460127558168550429338983532919169230310341479593312136389898463631326707565222982429187,8244907527749091940106649869133855065522137833423118961869776976091986076351210641317779130664564844719783449955772932,93417811408920155487058781418498338512671671569137920701152250139448912418728335789332065837253258127641518804003878825841345933790874282502,375035149791860123949304494662956741096067412204377168914528790919536583642706773103360447157920539606398872582560684415410874888,8301547911656409003974300989277811510366939958624413041454952647860589301397737881571687138405961910953442977691839013,70296009876374178536541433282463377578366765949536479672366783317581474940635514628885767365282592603511259292822677858856,1661570918507774910401012630371621941101471297699124720354334724098045236317497339221021725616256495258391645386599048893498486079460261020937132,1419776809398912479083967786723450469333384390284653959665545758027932156483215092930017197634849444113971758134088005177872715197358,297767842154853557047112851809169812399,8416059992164680459184986949568853887987952950879203245833677375566678430296151649911109849709221197034537240288668593,11403619072598411363012123892973623737003013072780825973512021061141109489381955825327498550504573506648564378428833738259727193970158537,20743132854905250770516506499117711515782311838107927864281822121655845107178154741492234796084727405886294451056375182240717,93417811408920155487058781418498338512671671569137920701152250139448912418728335789332065837253258116750489139410532206597321089594865855455,1392033866180779866683182575378529339877405757409844900299568511572251827603192031592090729381850837113553281863855609971477686889467,184593778523945972908932604529601253192419388093720073162306656076393191472059510936234848446471193985800786582543160505440395644340057254911]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 50859812086389424281238895030180796111381225465798220151838789555278817997709236512055844250526964259422239693303848322901614269880090721854514515452257331633448749665551984099890989127292842509569188946768356893348190792748947471644051345056881547340785934358647068674852061747904937536224493902068620517107182851657479180882764821225167575007792928569953158732513528970995277246663532941749406156683757313178742369811618699139480117171811161038307003525085061176015084942483802033617991179975214507344111535347811424558711279700878697186820361359683488471359789019849982228904659276302632300082054290388604543390602110965998418416565941275878306405145615387848560360627569218669985522709195145297552082424155995559017476451375385163707208357620864639764093760271926211796489567244180219464203344591541250045914391294599979533418824046063217652268429629234208870179030129235834562110258881915084918112495100255686899225175555801249504494569116796597336170686343647116418196421318076643045202859721737383710909196426290424842266055962294991116635918014681144618458775674311416781726830511204549776352581881500305947537511967077118047446919450168322393731615855541184924941655427029175700889976434214651959647944909769564770427619045330153512609081622885255015271381517194979695541971413245628460674501288909433829854730074116386167061571314641430583574030185026637542368264136418254568672625153551401938504548050439974102591489403567446754855062775579178452442438329760396777908294511323298275122479613759471446590194554936764447683965876624766633858227744024949235777249196274508632049086897629373092069210593077321512209853501648820163133953556401259538735407669181104337569609135792632666829189511812602915489306283142873315886117206095548094077706384425445800679604817071604900646770564393615983825861643710083534319460211062143527009629046611779128914804441322295565937559484518853010328466237926524274721634449206651731876956179086478856627837243535036374200054531774087294318021590765821067057308097477837543625211983078228341509117993163889266131429306509548241686595716088412583523975859056366763893288548559854508105581765668110949148373525329026988901013168422917181587048502874515854590886000344540115495538731850409718564616273667327964185235022863911640335409155358457074712583955537610239769959720880521077161319638122511329229156427614382110509341361704987404125461356800740002968776458957486100552758765353143221351430062163288859119503469150832489858863244324597243863181222044749801896728210683729271948896396026419528081849164873906048551445087172248880529511187878525351370067782513019448655066457192429526595881871568798347993209797630299449695040230790235267217770968202799784047323532450548831587069555369417233886140035094337924952163105118767887645732895908929503650679843719388266560615194614675486740530089787822267258163936144060337083895629479879953863575795676269139728338969663222858284076886054898629893585001626)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [37731153547164937260728178803876809202391078224246601596581253568795665419320879343916829896246880996542984072665]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 474 s14 11264 (Replay.Compact.unpack 474 11264 110725676293944429471644660334981156397195396870382734476289873792215930953916917112064169534050705387807287889481578679043432165103478416151074735949046483251751173495372286982006416113352484212354981695634863233377713215171535651209580578563317655241739042401323262551895110549496654084564406239669011342345317208158367390272867690633541098778885485768832350196862999026128125808707753110992411271510722780323759021895114239472796874737258365519502730431144319039690244596929858172190717000855657189792097207509341874582416797629689652283409873185873459798572879515603802529861958872473944959060481138305224986523794291895500354228946291288798371237328402901498444746660226254202959005653583614895747800422477084583568995522906329345412014447321519482675272654743232588525748515848135184018151892694866632761313774936550097994791546232146056700172775801512095299289583754648894884718627849774169903905611730365358365931194209355644782476619337539915688052719693030448186925369102949817943144387387404744893833704426205845796491096270704392983689897966394645214462699250766118975049240382668398290480393967216570011094862399287772257467791634456865314214395260252956298542567483494918441706915650187029045439318678904564191162102110915039752157422461242316680831859396600853124181656188622964797839177420852915232776567040675291400662381010293144693542513089195224936488166983383868859214739926425564686289229582991893388818659801660956711998734444674608516244069269890714427782768153774206041578758106441563238790052154763118221324565001087582214927137306550650188403897775419633133254826640713244801719001856995003254302774279263780940129286126536117797313964308037257182546584452218102617594747725820207166555712828494908554432689726895857444944533630980871723424398200113607128303268487986737026421652294447939718774693116627065986430177521305409466424590846401412472331992443073348219167406741161562192157307714209771856128766170227354195382406819024440717782797744053922346223114138148960899399046366063615158396487810890878806619413691492427341820293041568581205999941295074748077800398976195054571373912486845507593627174898807024227814152117599909602569642286277238102150770151766747358904985214736465418646704926212818106104323875177893588761190495428685088082300234144385402391250188258629055435575008665675725702704227501331297730962971666765569342089428846054655515144611679033238923412747629411695175545577359806187682831729129030792515311258447048296569131630960901868793854924520689740647974785428615599475391986518161740906520073601188357298510150354001922425470140720420355591076720681562132001976570505752717524420832173404452481968452808881887934535031705865736752126257096091541974994923568328920739648312462322409707880541174571137591141039723556950451808046196317)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503058266034865644250310225334004025296292364972146689775254066855674504 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))) 11737
  rw [show get s15 11737 = 3618503058266034865644250310225334004025296292364972146689775254066855674504 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503058266034865644250310225334004025296292364972146689775254066855674504)
    (b1 : f 1 = true)
    (b3 : f 3 = true)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b36 : f 36 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b52 : f 52 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b68 : f 68 = false)
    (b70 : f 70 = false)
    (b72 : f 72 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b87 : f 87 = true)
    (b88 : f 88 = false)
    (b90 : f 90 = true)
    (b102 : f 102 = false)
    (b104 : f 104 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503058266034865644250310225334004025296292364972146689775254066855674504 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503058266034865644250310225334004025296292364972146689775254066855674504 : Nat).testBit z.val → z.val=3 ∨ z.val=7 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=45 ∨ z.val=53 ∨ z.val=72 ∨ z.val=99 ∨ z.val=103 ∨ z.val=105 ∨ z.val=123 ∨ z.val=131 ∨ z.val=136 ∨ z.val=140 ∨ z.val=145 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=175 ∨ z.val=176 ∨ z.val=181 ∨ z.val=204 ∨ z.val=208 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b22,b26,b36,b49,b51,b52,b61,b65,b68,b70,b72,b76,b77,b80,b86,b87,b88,b90,b102,b104,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  have incl : [0,60,12,48,21] ⊆ d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> decide
  have hp : Physical d l z :=
    ⟨⟨inj,adj⟩,⟨holes,seen,dbl⟩,ends,fun x hx => (dbl x).mp
      (incl ((show CertV.ports ⊆ [0,60,12,48,21] by decide) hx))⟩
  have fit : Fit [0,60,12,48,21] [(22,25),(25,37)] d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨(22,25),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(25,37),by decide,fun _ => Iff.rfl⟩
  have result := Reuse27.last (plus l z d) (Reuse27.link hp orient incl fit)
  have b1 : plus l z d 1 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 0 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 0 0) (portPin (p:=z) (d:=d) (t:=l) hp 0 0 ins (by decide))
  have b3 : plus l z d 3 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j2.mpr trivial)
  have b4 : plus l z d 4 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j1.mpr trivial)
  have b12 : plus l z d 12 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j3.mp (eq.mp a))
  have b13 : plus l z d 13 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 12 0) (portPin (p:=z) (d:=d) (t:=l) hp 12 0 ins (by decide))
  have b22 : plus l z d 22 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 0) (portPin (p:=z) (d:=d) (t:=l) hp 21 0 ins (by decide))
  have b26 : plus l z d 26 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 0) (portPin (p:=z) (d:=d) (t:=l) hp 25 0 ins (by decide))
  have b36 : plus l z d 36 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 36 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
  have b49 : plus l z d 49 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 48 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 48 0) (portPin (p:=z) (d:=d) (t:=l) hp 48 0 ins (by decide))
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b52 : plus l z d 52 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 52 = true ↔ (∃ i,(z i).2.val=51 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 51 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
  have b61 : plus l z d 61 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 60 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 60 0) (portPin (p:=z) (d:=d) (t:=l) hp 60 0 ins (by decide))
  have b65 : plus l z d 65 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 0 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 0 1) (portPin (p:=z) (d:=d) (t:=l) hp 0 1 ins (by decide))
  have b68 : plus l z d 68 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 68 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j14.mp (eq.mp a))
  have b70 : plus l z d 70 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 5 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  have b72 : plus l z d 72 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j4.mpr trivial)
  have b77 : plus l z d 77 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 12 1) (portPin (p:=z) (d:=d) (t:=l) hp 12 1 ins (by decide))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b86 : plus l z d 86 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 1) (portPin (p:=z) (d:=d) (t:=l) hp 21 1 ins (by decide))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
  have b88 : plus l z d 88 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 88 = true ↔ (∃ i,(z i).2.val=23 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
  have b90 : plus l z d 90 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 1) (portPin (p:=z) (d:=d) (t:=l) hp 25 1 ins (by decide))
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j5.mp (eq.mp a))
  have b104 : plus l z d 104 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 104 = true ↔ (∃ i,(z i).2.val=39 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 39 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j15.mp (eq.mp a))
  have b112 : plus l z d 112 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j8.mpr trivial)
  have b113 : plus l z d 113 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 48 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 48 1) (portPin (p:=z) (d:=d) (t:=l) hp 48 1 ins (by decide))
  have b125 : plus l z d 125 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 60 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 60 1) (portPin (p:=z) (d:=d) (t:=l) hp 60 1 ins (by decide))
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b22 b26 b36 b49 b51 b52 b61 b65 b68 b70 b72 b76 b77 b80 b86 b87 b88 b90 b102 b104 b112 b113 b125

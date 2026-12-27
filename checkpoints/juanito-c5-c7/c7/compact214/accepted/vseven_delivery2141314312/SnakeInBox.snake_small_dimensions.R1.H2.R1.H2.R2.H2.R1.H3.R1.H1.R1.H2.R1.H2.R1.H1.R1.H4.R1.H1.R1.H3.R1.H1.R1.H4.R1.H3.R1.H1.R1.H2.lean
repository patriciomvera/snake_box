import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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

namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


private theorem peel_one {f : Nat → Bool} {m : Nat} (k : Nat)
    (h : Replay.Sat f m) (hk : f (k / 2) ≠ (k % 2 == 0)) :
    Replay.Sat f (m ^^^ (1 <<< k)) := by
  obtain ⟨i, hi, ei⟩ := h
  by_cases hik : i = k
  · subst hik; exact False.elim (hk ei)
  · refine ⟨i, ?_, ei⟩
    rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [hi, Ne.symm hik]

private theorem peel_all {f : Nat → Bool} :
    ∀ (ks : List Nat) (m : Nat), Replay.Sat f m →
    (∀ k ∈ ks, f (k / 2) ≠ (k % 2 == 0)) →
    (ks.foldl (fun acc k => acc ^^^ (1 <<< k)) m) = 0 → False
  | [], m, h, _, hm => by
    subst hm
    obtain ⟨i, hi, _⟩ := h
    simp at hi
  | k :: ks, m, h, hks, hm =>
    peel_all ks (m ^^^ (1 <<< k))
      (peel_one k h (hks k (List.mem_cons_self ..)))
      (fun x hx => hks x (List.mem_cons_of_mem k hx))
      hm

namespace Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 134705812644067)) (leaf 44964896879)) (.fork (.fork (leaf 4522433) (leaf 1178595087991454503742496931932)) (leaf 68727329169461))) (.fork (.fork (.fork (leaf 4407767) (leaf 653673446877058986333161201670)) (leaf 463107498759)) (.fork (leaf 56351433) (leaf 106113677861009)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 139105066770555)) (leaf 443375084243)) (.fork (leaf 54680061) (leaf 96211495673899))) (.fork (.fork (.fork (leaf 4456873) (leaf 1015176725534081272640691126410)) (leaf 34638307647519)) (.fork (leaf 58219437) (leaf 123709622395033))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 138004481663099)) (leaf 51809779796)) (.fork (.fork (leaf 53188935) (leaf 1257824460501553204927940493436)) (leaf 83022725570691))) (.fork (.fork (.fork (leaf 4424173) (leaf 911196409186092210184164016176)) (leaf 472235418401)) (.fork (leaf 57252663) (leaf 118211393151111)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 140204713140347)) (leaf 455456154355)) (.fork (leaf 55433817) (leaf 99517815234611))) (.fork (.fork (.fork (leaf 4489627) (leaf 1109271653573455062324326301760)) (leaf 62125695688749)) (.fork (leaf 38118957065) (leaf 130307766132963))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 138001260109979)) (leaf 48856629288)) (.fork (.fork (leaf 4563499) (leaf 1218209169838954549289179250796)) (leaf 69827109511271))) (.fork (.fork (.fork (leaf 4424089) (leaf 817101480593356630685620125706)) (leaf 466329117457)) (.fork (leaf 56728311) (leaf 109411541508227)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 140203773255855)) (leaf 451160662759)) (.fork (leaf 55040553) (leaf 97318524477487))) (.fork (.fork (.fork (leaf 4473241) (leaf 1079557465668652625655670014100)) (leaf 52228882915351)) (.fork (leaf 58384725) (leaf 125906229502117))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 138005018599635)) (leaf 54225993848)) (.fork (leaf 54303183) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 4440517) (leaf 990405230067978467210733617168)) (leaf 476933612333)) (.fork (leaf 57662313) (leaf 123705863905425)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 141304224686305)) (leaf 458677773053)) (.fork (leaf 55990941) (leaf 101717107974297))) (.fork (.fork (.fork (leaf 4497955) (leaf 1134023806189555049689116655690)) (leaf 66527500755017)) (.fork (leaf 42686259806) (leaf 132507192074449))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 18 37 7 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 136904298930329)) (leaf 47245819920)) (.fork (.fork (leaf 4538849) (leaf 1188499817268455153417690808416)) (leaf 69825364418591))) (.fork (.fork (.fork (leaf 4407803) (leaf 747749031476021552104815771662)) (leaf 464718308107)) (.fork (leaf 56531679) (leaf 106115557138605)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 139105067245789)) (leaf 445120127705)) (.fork (leaf 54860307) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 4456911) (leaf 1049843277800734667185862017064)) (leaf 44535523155985)) (.fork (leaf 58384685) (leaf 123710025212121))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 138004750229731)) (leaf 52883652708)) (.fork (leaf 53762445) (leaf 87421576536091))) (.fork (.fork (.fork (leaf 4440475) (leaf 940910596906454227163330347068)) (leaf 473980461859)) (.fork (leaf 57449295) (leaf 119311441666201)))) (.fork (.fork (.fork (.fork (leaf 4358455) (leaf 141303419248833)) (leaf 457066963705)) (.fork (leaf 55810695) (leaf 101716972740661))) (.fork (.fork (.fork (leaf 4489711) (leaf 1129066605497276867736515969096)) (leaf 62129722466349)) (.fork (leaf 41206341687) (leaf 132506252353681))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 138003407855771)) (leaf 50601672770)) (.fork (.fork (leaf 5021748) (leaf 1228113899115955198962762645616)) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4424133) (leaf 846815668756404478836625424406)) (leaf 470624609051)) (.fork (leaf 56924943) (leaf 114912858284231)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 140204578660475)) (leaf 452771472107)) (.fork (leaf 55237185) (leaf 99509896421429))) (.fork (.fork (.fork (leaf 4473289) (leaf 1104319288916514748262704726078)) (leaf 56630687899719)) (.fork (leaf 58384761) (leaf 129207986053219))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 139103322218653)) (leaf 437334549187)) (.fork (leaf 54499815) (leaf 95119231787051))) (.fork (.fork (.fork (leaf 4440565) (leaf 1010224359954776731096469012504)) (leaf 11545476112387)) (.fork (leaf 58022805) (leaf 123709085524113)))) (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 141304358904033)) (leaf 460288582399)) (.fork (leaf 56171187) (leaf 103915996946589))) (.fork (.fork (.fork (leaf 4506057) (leaf 1143928535577249675704961974350)) (leaf 68723570810925)) (.fork (leaf 43488321625) (leaf 134702322327605))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 136901614280857)) (leaf 46173003905)) (.fork (.fork (leaf 4538779) (leaf 1188499817268455151218130681952)) (leaf 69823216607263))) (.fork (.fork (.fork (leaf 4407791) (leaf 708149458509379421723259224078)) (leaf 464449839883)) (.fork (leaf 56498907) (leaf 106114751783085)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 139105067163771)) (leaf 443643552467)) (.fork (leaf 54712833) (leaf 96216999387271))) (.fork (.fork (.fork (leaf 4456887) (leaf 1049828770395719859609753681960)) (leaf 40133315338245)) (.fork (leaf 58384657) (leaf 123709622509721))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 138004481728715)) (leaf 52212482138)) (.fork (.fork (leaf 53582199) (leaf 2832537685053138941085243776625896084418019386)) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4432411) (leaf 931005867666333557036501762104)) (leaf 473711993635)) (.fork (leaf 57285435) (leaf 119311039013063)))) (.fork (.fork (.fork (.fork (leaf 4342047) (leaf 141302345474265)) (leaf 455724622579)) (.fork (leaf 55777923) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4489665) (leaf 1119166712108040132263515553860)) (leaf 62127843434513)) (.fork (leaf 39058595863) (leaf 131405666967751))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 138001528610971)) (leaf 50064736314)) (.fork (.fork (leaf 5014110) (leaf 1228109365533442170262822191216)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 4424109) (leaf 827006209981051255601953816590)) (leaf 467671458581)) (.fork (leaf 56892171) (leaf 113811198697607)))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 140204577906811)) (leaf 452503003883)) (.fork (leaf 55073325) (leaf 97318524526761))) (.fork (.fork (.fork (leaf 4473269) (leaf 1084509830141125496230477217846)) (leaf 56628540203047)) (.fork (leaf 58384743) (leaf 128108474212521))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(endC h 50 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 138005287166179)) (leaf 54628696190)) (.fork (leaf 54335955) (leaf 95118293082253))) (.fork (.fork (.fork (leaf 4440547) (leaf 990414902064898750246649135120)) (leaf 478410187567)) (.fork (leaf 57842559) (leaf 123708011454617)))) (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 141304358772929)) (leaf 460020114175)) (.fork (leaf 56138415) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 4506001) (leaf 1143928535060736335292688089166)) (leaf 66528305913909)) (.fork (leaf 42951385169) (leaf 133606435217507))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 137997233135739)) (leaf 48051224604)) (.fork (.fork (leaf 4555201) (leaf 1198399711211152762293703704676)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4424077) (leaf 767577834835439091427274178582)) (leaf 466060649233)) (.fork (leaf 56695539) (leaf 107211444477955)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 140200686117039)) (leaf 450892194535)) (.fork (leaf 54893079) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 4456945) (leaf 1064700371882249584611865968782)) (leaf 47832447049751)) (.fork (leaf 58384695) (leaf 124801751244899))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 138005018534011)) (leaf 53689057392)) (.fork (leaf 53942691) (leaf 88521223397517))) (.fork (.fork (.fork (leaf 4440493) (leaf 965653078595662189055595044870)) (leaf 475457037097)) (.fork (leaf 57629541) (leaf 120409073868827)))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 141303956283609)) (leaf 457335431929)) (.fork (leaf 55958169) (leaf 101716973625397))) (.fork (.fork (.fork (leaf 4489723) (leaf 1129071441495734758279226654792)) (leaf 65427854778423)) (.fork (leaf 42280214599) (leaf 132507057823917))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 138003676356763)) (leaf 51272843340)) (.fork (.fork (leaf 5218508) (leaf 1242966761957119472988094644342)) (leaf 76425118900227))) (.fork (.fork (.fork (leaf 4424161) (leaf 911196409186092210183895384112)) (leaf 470893077275)) (.fork (leaf 57088803) (leaf 118207768879239)))) (.fork (.fork (.fork (.fork (leaf 4276583) (leaf 140204578824415)) (leaf 454113813233)) (.fork (leaf 55401045) (leaf 99516876496949))) (.fork (.fork (.fork (leaf 4473321) (leaf 1109271653573446052925511303232)) (leaf 59929625501773)) (.fork (leaf 58384767) (leaf 130303738880045))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel))⟩,⟨(endC h 62 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 139104664461493)) (leaf 440421933773)) (.fork (leaf 54532587) (leaf 96210421899303))) (.fork (.fork (.fork (leaf 4456849) (leaf 1010224360840251973481186525208)) (leaf 26941189365777)) (.fork (leaf 58186665) (leaf 123709085573321)))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 141304358985919)) (leaf 461630923525)) (.fork (leaf 56318661) (leaf 105015105871919))) (.fork (.fork (.fork (leaf 4522393) (leaf 1163730740281207899548793618518)) (leaf 68726792233005)) (.fork (leaf 43891023967) (leaf 134702591025205))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 134706081079523)) (leaf 45501833335)) (.fork (.fork (leaf 4530727) (leaf 1188490447982663666200514658400)) (leaf 68727597867061))) (.fork (.fork (.fork (leaf 4407779) (leaf 673482905652448238364382052364)) (leaf 463241732871)) (.fork (leaf 56367819) (leaf 106113677893785)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 139105067032699)) (leaf 443509318355)) (.fork (leaf 54696447) (leaf 96214716899371))) (.fork (.fork (.fork (leaf 4456879) (leaf 1020129090227928585098253926428)) (leaf 37933755179011)) (.fork (leaf 58383297) (leaf 123709622493337))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 138004481728683)) (leaf 51944013910)) (.fork (.fork (leaf 53565813) (leaf 1262776220732490710621275799678)) (leaf 84122371432583))) (.fork (.fork (.fork (leaf 4424177) (leaf 931005867408065628105368862776)) (leaf 472369652513)) (.fork (leaf 57269049) (leaf 119307817394325)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 141302345441489)) (leaf 455590388467)) (.fork (leaf 55450203) (leaf 99517816021045))) (.fork (.fork (.fork (leaf 4489647) (leaf 1119161876109595754168954421316)) (leaf 62127843418129)) (.fork (leaf 38655893521) (leaf 131403384971311))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 138001394393243)) (leaf 49796268086)) (.fork (.fork (leaf 4972718) (leaf 1223161534459014884902752075886)) (leaf 69827243728991))) (.fork (.fork (.fork (leaf 4424105) (leaf 822053845287149898848545570828)) (leaf 467537224469)) (.fork (leaf 56875785) (leaf 109412615250051)))) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 140203907735727)) (leaf 452368769771)) (.fork (leaf 55056939) (leaf 97318524526737))) (.fork (.fork (.fork (leaf 4473257) (leaf 1084492905179650891422031331382)) (leaf 52232641437727)) (.fork (leaf 58384727) (leaf 127008827564131))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel))⟩,⟨(endC h 42 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 138005152948451)) (leaf 54494462076)) (.fork (leaf 54319569) (leaf 95115071037483))) (.fork (.fork (.fork (leaf 4440541) (leaf 990414902064831194602836918288)) (leaf 478275953455)) (.fork (leaf 57826173) (leaf 123705863938201)))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 141304358510783)) (leaf 458812007165)) (.fork (leaf 56007327) (leaf 102814874558491))) (.fork (.fork (.fork (leaf 4505991) (leaf 1143923699357457876775989264462)) (leaf 66528037642343)) (.fork (leaf 42817151055) (leaf 133606032564323))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 136905641205941)) (leaf 47380054034)) (.fork (.fork (leaf 4555177) (leaf 1193447346517305449837751713954)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4407807) (leaf 767577834835439090877182820374)) (leaf 464852542219)) (.fork (leaf 56548065) (leaf 106115691372719)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 140200551833775)) (leaf 445254361817)) (.fork (leaf 54876693) (leaf 97318390046765))) (.fork (.fork (.fork (leaf 4456929) (leaf 1059748007188411278803332268172)) (leaf 44535523156041)) (.fork (leaf 58384687) (leaf 124801482793059))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 22 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 138005018271867)) (leaf 53286355050)) (.fork (leaf 53926305) (leaf 88521223381137))) (.fork (.fork (.fork (leaf 4440477) (leaf 945862961526514563876414799934)) (leaf 475322802985)) (.fork (leaf 57465681) (leaf 120407060602907)))) (.fork (.fork (.fork (.fork (leaf 4358527) (leaf 141303956119745)) (leaf 457201197817)) (.fork (leaf 55827081) (leaf 101716973494325))) (.fork (.fork (.fork (leaf 4489713) (leaf 1129071441495703231432567619656)) (leaf 62129856897071)) (.fork (leaf 41743278143) (leaf 132506789388489))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 138003542139035)) (leaf 51004375112)) (.fork (.fork (leaf 5021876) (leaf 1238016210762704572061983604852)) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4424137) (leaf 886434585716887172541300916262)) (leaf 470758843163)) (.fork (leaf 57072417) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 140204578791547)) (leaf 453979579121)) (.fork (leaf 55253571) (leaf 99516339658901))) (.fork (.fork (.fork (leaf 4473315) (leaf 1109252612881106658073752371264)) (leaf 56630687948871)) (.fork (leaf 58384765) (leaf 130303738617901))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 15 31 5 (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 139104127590573)) (leaf 437468783299)) (.fork (leaf 54516201) (leaf 95119232573485))) (.fork (.fork (.fork (leaf 4440573) (leaf 1010224360840220446634527490072)) (leaf 25840603766799)) (.fork (leaf 58039191) (leaf 123709085573265)))) (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 141304358969537)) (leaf 461496689413)) (.fork (leaf 56187573) (leaf 105015105675311))) (.fork (.fork (.fork (leaf 4506097) (leaf 1143928535577249675705230409806)) (leaf 68725718556749)) (.fork (leaf 43756789853) (leaf 134702322458677))))) :=
  ⟨⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 136903761928345)) (leaf 46843117578)) (.fork (.fork (leaf 4538825) (leaf 1188499817268455153417153937504)) (leaf 69825364353055))) (.fork (.fork (.fork (leaf 4407799) (leaf 742796666782183246296282071052)) (leaf 464584073995)) (.fork (leaf 56515293) (leaf 106115288703129)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 139105067229307)) (leaf 444985893593)) (.fork (leaf 54843921) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 4456897) (leaf 1049843277505555235159850156072)) (leaf 43433863667727)) (.fork (leaf 58384671) (leaf 123709890928797))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 9 19 4 (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel))⟩,⟨(endC h 14 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 138004616012003)) (leaf 52615184480)) (.fork (leaf 53746059) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4440461) (leaf 935920755438411884356153589818)) (leaf 473846227747)) (.fork (leaf 57432909) (leaf 119311307448473)))) (.fork (.fork (.fork (.fork (leaf 4342103) (leaf 141302345490653)) (leaf 455858856691)) (.fork (leaf 55794309) (leaf 100617059360903))) (.fork (.fork (.fork (leaf 4489697) (leaf 1124119076801887445821395845190)) (leaf 62129454243913)) (.fork (leaf 40132468775) (leaf 132503030849709))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 138003407790235)) (leaf 50467438656)) (.fork (.fork (leaf 5014111) (leaf 1228113899115946189564484649072)) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4424129) (leaf 841863304062557166928214392852)) (leaf 467805692693)) (.fork (leaf 56908557) (leaf 113812943986823)))) (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 140204578398331)) (leaf 452637237995)) (.fork (leaf 55220799) (leaf 99509627953203))) (.fork (.fork (.fork (leaf 4473271) (leaf 1084509830362490931463398277174)) (leaf 56630151028807)) (.fork (leaf 58384753) (leaf 128108474425541))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 139100905971885)) (leaf 435857973953)) (.fork (leaf 54483429) (leaf 95118829920301))) (.fork (.fork (.fork (leaf 4440549) (leaf 1010214688548219814063071363096)) (leaf 7147429601283)) (.fork (leaf 58006419) (leaf 123709085196433)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 141304358904001)) (leaf 460154348287)) (.fork (leaf 56154801) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 4506025) (leaf 1143928535577245169356555534414)) (leaf 66528440279095)) (.fork (leaf 43354087511) (leaf 134702322065461))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 138001260044443)) (leaf 48453926946)) (.fork (.fork (leaf 4555259) (leaf 1208304440598833875861399470184)) (leaf 69826975162455))) (.fork (.fork (.fork (leaf 4424081) (leaf 812149115899509319876720771140)) (leaf 466194883345)) (.fork (leaf 56711925) (leaf 109411004637315)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 140202833862863)) (leaf 451026428647)) (.fork (leaf 55024167) (leaf 97318524280879))) (.fork (.fork (.fork (leaf 4465183) (leaf 1074605100974805312646807699506)) (leaf 48934106603593)) (.fork (leaf 58384713) (leaf 124802288115811))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 138005018599603)) (leaf 53823291506)) (.fork (leaf 53959077) (leaf 89619258433539))) (.fork (.fork (.fork (leaf 4440501) (leaf 980510172086854270676569718796)) (leaf 476799378221)) (.fork (leaf 57645927) (leaf 121506572230797)))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 141304224555201)) (leaf 458543538941)) (.fork (leaf 55974555) (leaf 101716973658265))) (.fork (.fork (.fork (leaf 4489725) (leaf 1129071441495734758279360872520)) (leaf 66524279136309)) (.fork (leaf 42548682827) (leaf 132507191861423))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 18 37 6 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 138004481400955)) (leaf 51407077454)) (.fork (.fork (leaf 53002939) (leaf 1252872095844639916863203786938)) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4424165) (leaf 911196409186092210184163819568)) (leaf 472101184289)) (.fork (leaf 57105189) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 4292895) (leaf 140204578857083)) (leaf 454248047345)) (.fork (leaf 55417431) (leaf 99517413531813))) (.fork (.fork (.fork (leaf 4489617) (leaf 1109271653573455062323789299776)) (leaf 61029808201775)) (.fork (leaf 58399683) (leaf 130307497681093))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 139105066262651)) (leaf 440556167885)) (.fork (leaf 54663675) (leaf 96210556149799))) (.fork (.fork (.fork (leaf 4456857) (leaf 1010224360840251973481320742936)) (leaf 29140078338053)) (.fork (leaf 58203051) (leaf 123709622067353)))) (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 141304358985975)) (leaf 461765157637)) (.fork (leaf 56335047) (leaf 105015105904687))) (.fork (.fork (.fork (leaf 4522423) (leaf 1163737994057491022557568221270)) (leaf 68727060930605)) (.fork (leaf 44562194537) (leaf 134705544077493))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 134705812644067)) (leaf 44964896879)) (.fork (.fork (leaf 4522433) (leaf 1178595087991454503742496931932)) (leaf 68727329169461))) (.fork (.fork (.fork (leaf 4407767) (leaf 653673446877058986333161201670)) (leaf 463107498759)) (.fork (leaf 56351433) (leaf 106113677861009)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 139105066770555)) (leaf 443375084243)) (.fork (leaf 54680061) (leaf 96211495673899))) (.fork (.fork (.fork (leaf 4456873) (leaf 1015176725534081272640691126410)) (leaf 34638307647519)) (.fork (leaf 58219437) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 138004481663099)) (leaf 51809779796)) (.fork (.fork (leaf 53188935) (leaf 1257824460501553204927940493436)) (leaf 83022725570691))) (.fork (.fork (.fork (leaf 4424173) (leaf 911196409186092210184164016176)) (leaf 472235418401)) (.fork (leaf 57252663) (leaf 118211393151111)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 140204713140347)) (leaf 455456154355)) (.fork (leaf 55433817) (leaf 99517815234611))) (.fork (.fork (.fork (leaf 4489627) (leaf 1109271653573455062324326301760)) (leaf 62125695688749)) (.fork (leaf 38118957065) (leaf 130307766132963)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 138001260109979)) (leaf 48856629288)) (.fork (.fork (leaf 4563499) (leaf 1218209169838954549289179250796)) (leaf 69827109511271))) (.fork (.fork (.fork (leaf 4424089) (leaf 817101480593356630685620125706)) (leaf 466329117457)) (.fork (leaf 56728311) (leaf 109411541508227)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 140203773255855)) (leaf 451160662759)) (.fork (leaf 55040553) (leaf 97318524477487))) (.fork (.fork (.fork (leaf 4473241) (leaf 1079557465668652625655670014100)) (leaf 52228882915351)) (.fork (leaf 58384725) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 138005018599635)) (leaf 54225993848)) (.fork (leaf 54303183) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 4440517) (leaf 990405230067978467210733617168)) (leaf 476933612333)) (.fork (leaf 57662313) (leaf 123705863905425)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 141304224686305)) (leaf 458677773053)) (.fork (leaf 55990941) (leaf 101717107974297))) (.fork (.fork (.fork (leaf 4497955) (leaf 1134023806189555049689116655690)) (leaf 66527500755017)) (.fork (leaf 42686259806) (leaf 132507192074449))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 136904298930329)) (leaf 47245819920)) (.fork (.fork (leaf 4538849) (leaf 1188499817268455153417690808416)) (leaf 69825364418591))) (.fork (.fork (.fork (leaf 4407803) (leaf 747749031476021552104815771662)) (leaf 464718308107)) (.fork (leaf 56531679) (leaf 106115557138605)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 139105067245789)) (leaf 445120127705)) (.fork (leaf 54860307) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 4456911) (leaf 1049843277800734667185862017064)) (leaf 44535523155985)) (.fork (leaf 58384685) (leaf 123710025212121))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 138004750229731)) (leaf 52883652708)) (.fork (leaf 53762445) (leaf 87421576536091))) (.fork (.fork (.fork (leaf 4440475) (leaf 940910596906454227163330347068)) (leaf 473980461859)) (.fork (leaf 57449295) (leaf 119311441666201)))) (.fork (.fork (.fork (.fork (leaf 4358455) (leaf 141303419248833)) (leaf 457066963705)) (.fork (leaf 55810695) (leaf 101716972740661))) (.fork (.fork (.fork (leaf 4489711) (leaf 1129066605497276867736515969096)) (leaf 62129722466349)) (.fork (leaf 41206341687) (leaf 132506252353681)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 138003407855771)) (leaf 50601672770)) (.fork (.fork (leaf 5021748) (leaf 1228113899115955198962762645616)) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4424133) (leaf 846815668756404478836625424406)) (leaf 470624609051)) (.fork (leaf 56924943) (leaf 114912858284231)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 140204578660475)) (leaf 452771472107)) (.fork (leaf 55237185) (leaf 99509896421429))) (.fork (.fork (.fork (leaf 4473289) (leaf 1104319288916514748262704726078)) (leaf 56630687899719)) (.fork (leaf 58384761) (leaf 129207986053219))))) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 139103322218653)) (leaf 437334549187)) (.fork (leaf 54499815) (leaf 95119231787051))) (.fork (.fork (.fork (leaf 4440565) (leaf 1010224359954776731096469012504)) (leaf 11545476112387)) (.fork (leaf 58022805) (leaf 123709085524113)))) (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 141304358904033)) (leaf 460288582399)) (.fork (leaf 56171187) (leaf 103915996946589))) (.fork (.fork (.fork (leaf 4506057) (leaf 1143928535577249675704961974350)) (leaf 68723570810925)) (.fork (leaf 43488321625) (leaf 134702322327605)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 136901614280857)) (leaf 46173003905)) (.fork (.fork (leaf 4538779) (leaf 1188499817268455151218130681952)) (leaf 69823216607263))) (.fork (.fork (.fork (leaf 4407791) (leaf 708149458509379421723259224078)) (leaf 464449839883)) (.fork (leaf 56498907) (leaf 106114751783085)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 139105067163771)) (leaf 443643552467)) (.fork (leaf 54712833) (leaf 96216999387271))) (.fork (.fork (.fork (leaf 4456887) (leaf 1049828770395719859609753681960)) (leaf 40133315338245)) (.fork (leaf 58384657) (leaf 123709622509721))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 138004481728715)) (leaf 52212482138)) (.fork (.fork (leaf 53582199) (leaf 2832537685053138941085243776625896084418019386)) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4432411) (leaf 931005867666333557036501762104)) (leaf 473711993635)) (.fork (leaf 57285435) (leaf 119311039013063)))) (.fork (.fork (.fork (.fork (leaf 4342047) (leaf 141302345474265)) (leaf 455724622579)) (.fork (leaf 55777923) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4489665) (leaf 1119166712108040132263515553860)) (leaf 62127843434513)) (.fork (leaf 39058595863) (leaf 131405666967751)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 138001528610971)) (leaf 50064736314)) (.fork (.fork (leaf 5014110) (leaf 1228109365533442170262822191216)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 4424109) (leaf 827006209981051255601953816590)) (leaf 467671458581)) (.fork (leaf 56892171) (leaf 113811198697607)))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 140204577906811)) (leaf 452503003883)) (.fork (leaf 55073325) (leaf 97318524526761))) (.fork (.fork (.fork (leaf 4473269) (leaf 1084509830141125496230477217846)) (leaf 56628540203047)) (.fork (leaf 58384743) (leaf 128108474212521))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 138005287166179)) (leaf 54628696190)) (.fork (leaf 54335955) (leaf 95118293082253))) (.fork (.fork (.fork (leaf 4440547) (leaf 990414902064898750246649135120)) (leaf 478410187567)) (.fork (leaf 57842559) (leaf 123708011454617)))) (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 141304358772929)) (leaf 460020114175)) (.fork (leaf 56138415) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 4506001) (leaf 1143928535060736335292688089166)) (leaf 66528305913909)) (.fork (leaf 42951385169) (leaf 133606435217507))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 137997233135739)) (leaf 48051224604)) (.fork (.fork (leaf 4555201) (leaf 1198399711211152762293703704676)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4424077) (leaf 767577834835439091427274178582)) (leaf 466060649233)) (.fork (leaf 56695539) (leaf 107211444477955)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 140200686117039)) (leaf 450892194535)) (.fork (leaf 54893079) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 4456945) (leaf 1064700371882249584611865968782)) (leaf 47832447049751)) (.fork (leaf 58384695) (leaf 124801751244899))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 138005018534011)) (leaf 53689057392)) (.fork (leaf 53942691) (leaf 88521223397517))) (.fork (.fork (.fork (leaf 4440493) (leaf 965653078595662189055595044870)) (leaf 475457037097)) (.fork (leaf 57629541) (leaf 120409073868827)))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 141303956283609)) (leaf 457335431929)) (.fork (leaf 55958169) (leaf 101716973625397))) (.fork (.fork (.fork (leaf 4489723) (leaf 1129071441495734758279226654792)) (leaf 65427854778423)) (.fork (leaf 42280214599) (leaf 132507057823917)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 138003676356763)) (leaf 51272843340)) (.fork (.fork (leaf 5218508) (leaf 1242966761957119472988094644342)) (leaf 76425118900227))) (.fork (.fork (.fork (leaf 4424161) (leaf 911196409186092210183895384112)) (leaf 470893077275)) (.fork (leaf 57088803) (leaf 118207768879239)))) (.fork (.fork (.fork (.fork (leaf 4276583) (leaf 140204578824415)) (leaf 454113813233)) (.fork (leaf 55401045) (leaf 99516876496949))) (.fork (.fork (.fork (leaf 4473321) (leaf 1109271653573446052925511303232)) (leaf 59929625501773)) (.fork (leaf 58384767) (leaf 130303738880045))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 139104664461493)) (leaf 440421933773)) (.fork (leaf 54532587) (leaf 96210421899303))) (.fork (.fork (.fork (leaf 4456849) (leaf 1010224360840251973481186525208)) (leaf 26941189365777)) (.fork (leaf 58186665) (leaf 123709085573321)))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 141304358985919)) (leaf 461630923525)) (.fork (leaf 56318661) (leaf 105015105871919))) (.fork (.fork (.fork (leaf 4522393) (leaf 1163730740281207899548793618518)) (leaf 68726792233005)) (.fork (leaf 43891023967) (leaf 134702591025205))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 134706081079523)) (leaf 45501833335)) (.fork (.fork (leaf 4530727) (leaf 1188490447982663666200514658400)) (leaf 68727597867061))) (.fork (.fork (.fork (leaf 4407779) (leaf 673482905652448238364382052364)) (leaf 463241732871)) (.fork (leaf 56367819) (leaf 106113677893785)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 139105067032699)) (leaf 443509318355)) (.fork (leaf 54696447) (leaf 96214716899371))) (.fork (.fork (.fork (leaf 4456879) (leaf 1020129090227928585098253926428)) (leaf 37933755179011)) (.fork (leaf 58383297) (leaf 123709622493337))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 138004481728683)) (leaf 51944013910)) (.fork (.fork (leaf 53565813) (leaf 1262776220732490710621275799678)) (leaf 84122371432583))) (.fork (.fork (.fork (leaf 4424177) (leaf 931005867408065628105368862776)) (leaf 472369652513)) (.fork (leaf 57269049) (leaf 119307817394325)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 141302345441489)) (leaf 455590388467)) (.fork (leaf 55450203) (leaf 99517816021045))) (.fork (.fork (.fork (leaf 4489647) (leaf 1119161876109595754168954421316)) (leaf 62127843418129)) (.fork (leaf 38655893521) (leaf 131403384971311)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 138001394393243)) (leaf 49796268086)) (.fork (.fork (leaf 4972718) (leaf 1223161534459014884902752075886)) (leaf 69827243728991))) (.fork (.fork (.fork (leaf 4424105) (leaf 822053845287149898848545570828)) (leaf 467537224469)) (.fork (leaf 56875785) (leaf 109412615250051)))) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 140203907735727)) (leaf 452368769771)) (.fork (leaf 55056939) (leaf 97318524526737))) (.fork (.fork (.fork (leaf 4473257) (leaf 1084492905179650891422031331382)) (leaf 52232641437727)) (.fork (leaf 58384727) (leaf 127008827564131))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 138005152948451)) (leaf 54494462076)) (.fork (leaf 54319569) (leaf 95115071037483))) (.fork (.fork (.fork (leaf 4440541) (leaf 990414902064831194602836918288)) (leaf 478275953455)) (.fork (leaf 57826173) (leaf 123705863938201)))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 141304358510783)) (leaf 458812007165)) (.fork (leaf 56007327) (leaf 102814874558491))) (.fork (.fork (.fork (leaf 4505991) (leaf 1143923699357457876775989264462)) (leaf 66528037642343)) (.fork (leaf 42817151055) (leaf 133606032564323))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 136905641205941)) (leaf 47380054034)) (.fork (.fork (leaf 4555177) (leaf 1193447346517305449837751713954)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4407807) (leaf 767577834835439090877182820374)) (leaf 464852542219)) (.fork (leaf 56548065) (leaf 106115691372719)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 140200551833775)) (leaf 445254361817)) (.fork (leaf 54876693) (leaf 97318390046765))) (.fork (.fork (.fork (leaf 4456929) (leaf 1059748007188411278803332268172)) (leaf 44535523156041)) (.fork (leaf 58384687) (leaf 124801482793059))))) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 138005018271867)) (leaf 53286355050)) (.fork (leaf 53926305) (leaf 88521223381137))) (.fork (.fork (.fork (leaf 4440477) (leaf 945862961526514563876414799934)) (leaf 475322802985)) (.fork (leaf 57465681) (leaf 120407060602907)))) (.fork (.fork (.fork (.fork (leaf 4358527) (leaf 141303956119745)) (leaf 457201197817)) (.fork (leaf 55827081) (leaf 101716973494325))) (.fork (.fork (.fork (leaf 4489713) (leaf 1129071441495703231432567619656)) (leaf 62129856897071)) (.fork (leaf 41743278143) (leaf 132506789388489)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 138003542139035)) (leaf 51004375112)) (.fork (.fork (leaf 5021876) (leaf 1238016210762704572061983604852)) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4424137) (leaf 886434585716887172541300916262)) (leaf 470758843163)) (.fork (leaf 57072417) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 140204578791547)) (leaf 453979579121)) (.fork (leaf 55253571) (leaf 99516339658901))) (.fork (.fork (.fork (leaf 4473315) (leaf 1109252612881106658073752371264)) (leaf 56630687948871)) (.fork (leaf 58384765) (leaf 130303738617901))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 139104127590573)) (leaf 437468783299)) (.fork (leaf 54516201) (leaf 95119232573485))) (.fork (.fork (.fork (leaf 4440573) (leaf 1010224360840220446634527490072)) (leaf 25840603766799)) (.fork (leaf 58039191) (leaf 123709085573265)))) (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 141304358969537)) (leaf 461496689413)) (.fork (leaf 56187573) (leaf 105015105675311))) (.fork (.fork (.fork (leaf 4506097) (leaf 1143928535577249675705230409806)) (leaf 68725718556749)) (.fork (leaf 43756789853) (leaf 134702322458677)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 136903761928345)) (leaf 46843117578)) (.fork (.fork (leaf 4538825) (leaf 1188499817268455153417153937504)) (leaf 69825364353055))) (.fork (.fork (.fork (leaf 4407799) (leaf 742796666782183246296282071052)) (leaf 464584073995)) (.fork (leaf 56515293) (leaf 106115288703129)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 139105067229307)) (leaf 444985893593)) (.fork (leaf 54843921) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 4456897) (leaf 1049843277505555235159850156072)) (leaf 43433863667727)) (.fork (leaf 58384671) (leaf 123709890928797))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 138004616012003)) (leaf 52615184480)) (.fork (leaf 53746059) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4440461) (leaf 935920755438411884356153589818)) (leaf 473846227747)) (.fork (leaf 57432909) (leaf 119311307448473)))) (.fork (.fork (.fork (.fork (leaf 4342103) (leaf 141302345490653)) (leaf 455858856691)) (.fork (leaf 55794309) (leaf 100617059360903))) (.fork (.fork (.fork (leaf 4489697) (leaf 1124119076801887445821395845190)) (leaf 62129454243913)) (.fork (leaf 40132468775) (leaf 132503030849709)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 138003407790235)) (leaf 50467438656)) (.fork (.fork (leaf 5014111) (leaf 1228113899115946189564484649072)) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4424129) (leaf 841863304062557166928214392852)) (leaf 467805692693)) (.fork (leaf 56908557) (leaf 113812943986823)))) (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 140204578398331)) (leaf 452637237995)) (.fork (leaf 55220799) (leaf 99509627953203))) (.fork (.fork (.fork (leaf 4473271) (leaf 1084509830362490931463398277174)) (leaf 56630151028807)) (.fork (leaf 58384753) (leaf 128108474425541))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 139100905971885)) (leaf 435857973953)) (.fork (leaf 54483429) (leaf 95118829920301))) (.fork (.fork (.fork (leaf 4440549) (leaf 1010214688548219814063071363096)) (leaf 7147429601283)) (.fork (leaf 58006419) (leaf 123709085196433)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 141304358904001)) (leaf 460154348287)) (.fork (leaf 56154801) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 4506025) (leaf 1143928535577245169356555534414)) (leaf 66528440279095)) (.fork (leaf 43354087511) (leaf 134702322065461))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 138001260044443)) (leaf 48453926946)) (.fork (.fork (leaf 4555259) (leaf 1208304440598833875861399470184)) (leaf 69826975162455))) (.fork (.fork (.fork (leaf 4424081) (leaf 812149115899509319876720771140)) (leaf 466194883345)) (.fork (leaf 56711925) (leaf 109411004637315)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 140202833862863)) (leaf 451026428647)) (.fork (leaf 55024167) (leaf 97318524280879))) (.fork (.fork (.fork (leaf 4465183) (leaf 1074605100974805312646807699506)) (leaf 48934106603593)) (.fork (leaf 58384713) (leaf 124802288115811))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 138005018599603)) (leaf 53823291506)) (.fork (leaf 53959077) (leaf 89619258433539))) (.fork (.fork (.fork (leaf 4440501) (leaf 980510172086854270676569718796)) (leaf 476799378221)) (.fork (leaf 57645927) (leaf 121506572230797)))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 141304224555201)) (leaf 458543538941)) (.fork (leaf 55974555) (leaf 101716973658265))) (.fork (.fork (.fork (leaf 4489725) (leaf 1129071441495734758279360872520)) (leaf 66524279136309)) (.fork (leaf 42548682827) (leaf 132507191861423)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 138004481400955)) (leaf 51407077454)) (.fork (.fork (leaf 53002939) (leaf 1252872095844639916863203786938)) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4424165) (leaf 911196409186092210184163819568)) (leaf 472101184289)) (.fork (leaf 57105189) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 4292895) (leaf 140204578857083)) (leaf 454248047345)) (.fork (leaf 55417431) (leaf 99517413531813))) (.fork (.fork (.fork (leaf 4489617) (leaf 1109271653573455062323789299776)) (leaf 61029808201775)) (.fork (leaf 58399683) (leaf 130307497681093))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 139105066262651)) (leaf 440556167885)) (.fork (leaf 54663675) (leaf 96210556149799))) (.fork (.fork (.fork (leaf 4456857) (leaf 1010224360840251973481320742936)) (leaf 29140078338053)) (.fork (leaf 58203051) (leaf 123709622067353)))) (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 141304358985975)) (leaf 461765157637)) (.fork (leaf 56335047) (leaf 105015105904687))) (.fork (.fork (.fork (leaf 4522423) (leaf 1163737994057491022557568221270)) (leaf 68727060930605)) (.fork (leaf 44562194537) (leaf 134705544077493))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x554128838707120e140bc814d030205140c4813d031e092c0ca828f0422066c113835f069206841da84c50532034c0d682a101e20a9407281b70556136c26e81bd0716081423584690566084c118822d03b20c0c17782f705e6129229ec0010016002400a8003001e001c0098011062e0c6418d832707960c7418f832f071a081c104820b041e086408f823704760494094812d048600ec293811b0a72057c131816702de05dc0bf8187044a0a1c0ca853d08be10ac1f98535046a08541148189056a0a540c0827d037e068c0bc81b9053605c413881b5035e05a410e81b10366099429681b702c20a3c0de8257044e0acc0a981d1029615040a1813b0492150c1af82108a7b00040058009002a000c00780070026004419483cb079e0c7418f838d002e047410c803b03c2077c0e081bb0a4e046c0f88113045e0aa40d8829d034a067c0cc828b0316060c0bd817302d6099c29d81b9037e070c15a81d1046a115c10a853d052e08a41e8853f04ca05a40b8827302f208740c0827f03120a2414882270a82150c09d81430296054c12b825f042e0e1c1c48385089a0ed426d809701ca0294078807101a213041ad84bc8a8700040058003001e004418b831906360c9418e831f065e005c08e82070412082c107811f046e08ec0928129025a090c0f08527023607c4089813504920914108812f06aa0dbc1a4823f098a083407b83b306b6040c07e84bc8a83000415c82c3005a149c08c81f90786088417d8301092d14fe000800b0006003c008831706320c6c192831d063e0cbc00b811d040e0824105820f023e08dc11d8125025204b412181e10a4e046c0f881130a72058412e8257042e054c1c38389070a11340a58143027604d41248245042204bc1a4823f098a0834069838301e2039426d453d8002002c008831706320c6c18e831f065e0e3400b811d040e0824105820f0432047c11b823b024a04a4096824303c2149c08d81f1022614e40cb828f0512089c0c4818102f205c40b4826502c2097412b821702a60e1c1c48385076a11340a584db0286039409d80f10492034c108835f0692131229dc00100160054003801300220c5c18c831b07960c7418f832f071a005c08e82070412082c1078219023e08dc11d8125025204b412181e10a4e046c0f881130a7214b41538197051e06bc1448227053606240d18181052a05e4114817107b20f440b4826502c209740ad821702aa0e1c1c48385076a05340a2813d0a76085412b81530296050c09d824904220d24262809301a60294078808901ca147c26d847d09b914ee000800b002a000c007801300220c5c18c831b056e0c9418e831f065e005c00682070412082c107811f046e08ec09281e1082a0dcc20784db041a031c072823f019e03c409780a7015a034c12284af0496132c10883e1099114e6000800b0006003c18b831906360c9418e831f065e081c104820b041e047c11b823b024a04a40968243026604e40a0814902a2056412a8153042a052c1b98143041a04ec11f8135048a04ba29bc0010016002400a8003001e001c009831706320c6c19383cb079e0c7418f832f071a081c104820b041e086408f823704760494094812d048604cc09c81410292054422d8421083e0fd41ec8235044a08541178229056609540de815f036e098c1528167035a05bc0d48177034605fc14a8187032a0a1a29ac009002a000c00783270076117c2168235044a0ad414481bf032e06e429681b5036114c6000800b002a000c0078011062e0c6418d8325063a0c7c1978017023a081c104820b041e047c11b823b024a0784293811b03e2044c0b0815b0a62055410a814d082a0dcc2088145041a04f411f812f048a04d4125813b0422050c1af835506de0d240a584c504a2024c10980a506ca01dc26945338002002c00480150006003c18b831906360c9418e831f065e0e3410382090416083c10c811f046e08ec092844307560eb4119820d042a0abc11f81b7025e0a9412281ad026a0a6409d81a10286066c0a5819502a6063c12b818902c20604132817902e205a2298c0010016000c0078011062e0c6418d8325063a0c7c1978017023a081c104820b041e047c11b823b024a04a40968243026604e40a0814902a20784293811b03e2044c12a825704ba054c12782170296084c1c38389070a0e2c0a18367027604d41248245042204bc1af823f098a0834069838301e2039426d452b8002002c001800f062e0c6418d8325063a0c7c19782070412082c107811f046e08ec09283ab0a5608340a9823f029604bc0a18245027604d2297c0010016002400a8003001e001c009831706320c6c19383cb079e0c7418f832f071a081c104820b041e086408f823704760494094812d048604cc09c81410292054401d844508b6108420f83f507b208cc11a8225042a08bc11482b504aa0abc0af81b704c60a940b381ad02de06a40bb81a302fe0a540c38195050d14b614e81a5000e004c1e583cf033a0a5c0d1822905360fcc0d782a7045d14ae000800b00120054001800f000e004c1e683cf071a086401d844308b210b421083ad046608d4117822b042a0ad412b82af02c206dc13282a502d206b40b8829902f206840c0819b031206540c745298012005401d81df037e0ac415a823308c208d2293c1170229) (q (ReplayFast.packedGroup 5 0xed414c84db09ba06b4150837f040a11ac23482a5099608b415583db05c208c417984a08a6f00040058009002a000c007800700260c9c1e7838d003e086401d81df038206ec29c815f04c6059c0b7817702fe061c29e840d044a0a1c1448195051e06241408227030205e40b8816904d609940b0853103d20b5418685370a8204ec0a1814b02a6095c10a8441085608cc11782b1055206e40d8853a8a8300040058011062e0c6418d831d063e0cbc10382090416083c08f823704760494094812d0486149c08d82490a860d7c1084537805a14f418281f9078a0f04111821b06120b641668535093201a403680668a5f00040058009002a000c00780070026004418b831906360c9c1e583cf063a0c7c197838d003e081c104820b041e086408f823704760494094812d0486149c08d853902be098c0b3816f02ee05fc0c3853d060a10342228421083e0fd41ec8233044a08541178229050e0a240ca828f03120a0414a82270302068c0bc81a902e206b40b482a504ca06dc0b08531055e095c0f482d50386054c0e6814b0a6a050c111813b078a09242a1835f042114f6000800b00120054001800f000e004c008831706320c6c19383cb079a0f3c18e831f065e0e3410382090416083c10c811f046e08ec0928129025a090c01d8527023614e40af826302ce05bc0bb817f030e14f4115845b0842107c1fa83d90a5e14dc11a8225042a08bc11481d1056a0a1c0df81b9054e06bc0d581a5052e065c1478289044e06240c0827d02f205c41388169043a09942a0816104ae054c0a58143027609242a1835f042114f6000800b00120054001800f000e004c0088327079a0f3c1c68017003e008c08e803104320784293811b03e2044c29c815f04c6059c0b7817702fe061c29e85290a5e14ac25381b9044a011402881b5050e012c02c81b1008e015402b852d0902065c1478289044e0624140818102f209dc0b8827102d20874132853104ba07a416a82c1042e0e1c1c48385076a14d411183c5073a12fc04880d1014a03c4037808101ca136c26e841506fa0dec239846f095a14940f683a1086a10c410f84ff05be0b1c16581fd092914d6293811902360bb4166848b06ae123229ec0010016002400a8003001e001c0098011062e0c6418d8325079e0c7418f832f071a005c08e8039040e0824105820f0432047c11b823b024a00ec0f081df038206ec2938119023607c4089843f0a7a116421683ab075a08d4117820d042a0ad4154823f037e06c409781b90a5a09141538197026a064409d818b0286060c0a5817b02a605cc12b816b02c2099c132816304be05a412c821702e2) (ReplayFast.packedGroup 4 0xe7409d813504920914108812f069208fc262820d01ee0d6c1c1810301fa12da299c0010016001c0098005056e0ae416183d3071a047401682190a4e046408d81f1057e044c29c853d061614cc10b825d04be099412b816904da054c0b88273029605e410e8143030209fc09d82830a8607e41e283c3078210241118221043608c416c830f05ea0bc425184970936123c1ac833f067a0b7424345338002002c00480150006003c0088329063a0c7c08e8527023607c4089853d081a14dc1c38385076a11bc26e8097018e029406780710176130421c85208a6f002400a800700260f341e7803b03be14f4206852f033a068c221842d084208cc117822b05620a6c0dc82a7035d14be000800b00120054001800f000e004c0028011062e0c6418d82b7064a0f341e7831d063e0cbc1c68017023a00e400682070412082c1078219023e08dc11d8125007607840ef8527023607c4089853d061610340cb81910316060c0bd817302d6099c0b1852f045614dc221842d07560eb4119822f041a08541588533047e09640dc81c3025e055415381d7048a053409a8145027604f40a1824b029608440a9835f06aa0dbc1a48257098a058412f80c101a6099410b80cf01e205a41c480a7015a03940b884af02f206040c4818f032a0a3c0cd82270342))) (q (ReplayFast.packedGroup 3 0xaa40d88527045611141ec823304520ac414b81b9034a0a9c0d781aa8a4f00040058009002a000c00780070026004418b831906360c9419383cb063a0c7c197838d002e007c08e82070412082c1078219023e08dc11d8125025204b4121803b03c2077c0e08527023607c4089853902be098c0b3816f02ee05fc29e8305081a14bc29b8225053a14b40d281b9055a067c14b81bf0562066411481c304660a2c1e881c9039a073c0e881d503b2110421b843b087a062c10a818302f605cc0b582670a66089c148828903120a040c0817902e205a413281610a62097412b81e905aa085c0a98535070e0e140a582230286) (q (ReplayFast.packedGroup 1 0x4c1e683cf0076077c29e840d0a5e08bc22383f5046608ac1588527037206d40d8452f80120054003801307960f3401d81df038206ec29e840d0a5e) (ReplayFast.packedGroup 0 0x48015000e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x1000000000000201008000000081000000050400810081010260 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000201008000000081000000050400810081010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x6040bc817102d209942a085430a8a098c0af853f04220d7c26280f7020603f425e835b06ee083411e812d048604cc09c81410292054429e81568a8b0b14294816704d605bc10d817704ee05fc10f8281077a063c14782268a63000400580150006003c008831706320c6c1928327063a0c7c197838d002e00c4103820b041e086408f81210472048c0f08527023614a40cb853103fa10741128289031206040bc817102d209940b085410a86056c2a282110a7e057c12e8263042e059c1c4816f02ee05fc0c38287032a0a3c0cd82270342151c0a5814302760924121812d047a08341ad84bd017e034406780f101560394261846709b9151e00480150006003c003801305760ca41e683cf0466054c128825704260854160842b083e1214117822b038e0a640e181ad055e06dc15245458002002c00480150006003c003801300220c5c18c831b058a0c9419483d3063a0c7c197838d002e081c105820f0432047c090823902460784293811902360d7c26280930182034c07b810b014a033c0788103022201c404180ad01ca03f408384bd06b60ddc10684c1047a1054215841f081e04b426d850b0996090c10b83e1026613bc09c821b028209ac0a4826302a2096c0ab45318002002c001800f00220c5c18c831b064a0c7418f832f071a005c01382070416083c10c811f024208e409181e10a4e046408d853105be07cc29d816904ca15042a1854504c6057c29f821106be131407b810301fa12f41ad8377041a08f40968243026604e40a0814902a214f40ab453f8002002c18b831906360c7418f832f040e082c107811f024208e4091812702560904123853f027205440a481408a8b001416282bb057a059c135816f043605dc0bf85450a6e06241408181044605e416982db04e208741648483092a012402580428a8b0004005801305860b141c68017001a0784293811b0196039c06780f10162034406c84bd09de13a41cd83d709c9150e000800b062e0c6418d831d063e0cbc103820b041e047c09082390246049c09582410a4e046c1c3836f042e084412e82470a7e04e40a88149028114ee00282bb057a14a40cb81910316060c0bd817104e605e410e818105920a0c241822300920b4c16d804b00861252298c00100160c5c18c831b063a0c7c197838d040e082c1078219023e048411c8123024e04ac1208527023614c413285410a760e1c1b7821704220974123853f027205440a481408a8300040058011062e0c6418d831d063e0cbc08e82070416083c08f81210472048c093812b0482149c0f88113070a0d5410b821104ba091c29f813902a205240a045318a52065c0c8818b030605ec0b981690a6205c404e8279014a14bc10f453f8002002c001800f062e0c6418d8325063a0c7c19782070416083c08f81210472048c0ac825502a608540a583730286083409d823d0492090c096453b8002002c001800f00260c5c18c831b05860b14192831d063e0cbc1c68017001a081c105820f0432047c09082390246049c095824103c2149c08c811b0a76087c29780a50122024c04c809b013a12f429c853706b60e6c1bb835d042206241068247030208f409c8179025a05040b88243029205440ab853d04c609ac10d84ef09d20f5c272453b8002002c00480150006003c0038013062e0c6418d82c5064a0c9c1e9831d063e0cbc1c68017040e082c1078219023e048411c812303c2149c08c811b0a52065c0c8818b030609e40b8853b097a0d6c1bb835d041a08f40968243026604e40a0814902a2055c29e826302ce09ac0b7821b04ee06040c482890a6e089404e80e7085a108405280f10106036428584ef07ae13a229ec015001e005c0f0815f04b6056412a821702a608540a584150286136c09d80e5049203c410880d3098914ee000800b0006003c18b831906360c9418e831f065e0e34103820b041e086408f81210472048c093812b0482034407e80f10206039c07b85370312060413b816f02ce098c0af815902a6052c0a1813b0a72084412382490272090c0a0812d029208f40a8820d04aa0dcc10a45398022005c0f0852702360d7c26245378a5214dc0c74529800e004c1e583cd079e08cc01d81df056206e429481a5033a0a5c0d1822907b20fcc115822f05360a9c0d74537802a000c0078327032e0a3c1448227044a106c2814535802e04740f0852703e2044c295809101a20294078806f01ca12b41be84da8a6700040058011071a047410c8527023607c40898395069e0dec190821f0a5609e4068817101e205a4072826504ba085c1c3838909b514c600a8003001e001c00982c5064e0f2c00b81e10a5206940b4826d02e2086c0bc82790302087c0c4818f0a5e029404d84ef09d20f5c1148297032e0a3c1448227044a106c281452f8002002c00a800f00260c741c6802500fa01fc27c84f30852105c0f784f08a5b00040058003001e004418b831906360c9418e831f065e005c08e82070416083c08f81210472048c093812b04820784293811b03e2044c0b0825d04ae085c1278387070a05240a081390266091c1218211025a0d7c11e84c5041a03dc1ad810301fa12f2295c01703c2149c08c811b09720dac25f4529800e004c1e683cf046600ec0ef82b1037206d40d881ab053a06bc11582a707ea08ba293c1170229) (q (ReplayFast.packedGroup 6 0xf3c18e831f065e0e3408e8029040e082c10782190466047c09082390246149c0f881130a62057c12e8263042e059c135838302de09c410d820d02ee09dc10e823d02fe04b40c38243031a0a1c1468225033610742168421075a0684117822b042a0a6412b81ad02a60a940a581b702860abc09d81c3049207141088483069207d41648539043e024c1ca8397014a14ba298c0010016002400a8003001e001c0098005062e0c6418d82c505760c9419382bd079a0f3c18e831f065e0e3408e8029040e082c10782190466047c09082390246149c0f881130a5214c4295826502c215042a185370a6606240c081790a76057c131816704d605bc138821b02ee09dc10e83c102fe089c0c3828f031a0a1c146822503361074216842107560eb40d0822f0456083410a8299047a095c0d6812d02a60a94121814b036e050c157813b038609240e2821109060d240fa82c90a72087c0498395072e0294297453b8002002c001800f00220c5c18c831b058a0c94193831d063e0cbc1c6811d040e082c1078219023e048411c81230a4e046408d81f1022614a429f821106be0d2429c80930182034c05280cf01e2020c04480ad015e039429d835b06ee083411e812d048604cc09c8141029205440ab82550a7a085413183ad02ce09ac112816f043605dc1e0817f044e061c14782868a7700040058003001e0c5c18c831b058a0c94193831d063e0cbc1c682070416083c10c811f024208e40918127025609040988137027e051c0a785290a7614b410b821504a6095412d815104c605240b3826b028205bc10d813902ee0f04099817f044e090c0c3828f025a0a1c11e822507560832296c0010016002400a800f000e004c00883d3065e0e34293811b082610ac20f8411081e142c2688403099514ee000800b002a000c007801300220c5c18c831b064a0c7418f832f023a081c105820f023e048411c81230a4e046c0f88113071214ec226841506fe08542658255084e05440a48141027204cc121812d047a08341d5851f086610bc26845338002002c001800f062e0c6418d82c5064a0c9c18e831f065e0e34103820b041e086408f81210472048c2948197031e0a241478225044e0eac1d683c1041a085410d823d04d604b4131824302be04cc12a813902a205240a0453780120054001800f000e004c00282bb064e0af41e683cf023a00a401c82330076077c15881b90a4e07c40898529032e06440c5818302f605c4139817904f208740c081890506063c1448545032a0a3c11281b70556066c113841b083a11642168421082e0abc0d08409078a08bc11581c3056a0a641188223054e07140ee823505420c44241830b060a0c240fa82e3059212ac116821f040a0fbc1ca850709f60274052807e8a570b1429481970322062c0c1817b02e605a41368171043605e41e08181044e0624147818e8a630004005800505760af41c6811d043208cc293811b03e2044c29481970322062c0c1817b0a620d3c1a3837b064214ac06880fd01e2040c07280f70a6e0dbc2a1821104ca14fc0b4853302e209cc0bc821d03020b240c484830a8a07140db81c3055d14de000800b000a0aec15e838d043208cc29481970322062c0c1817b0a72084429f85330a76085c12e826502d205c41398179043a06041648189090615140e281b703860aba29dc0110a4e046c1c484da8a630004005838d002e047410c81e10a4e07c408985310a56024406880fd014a03c4081806f0102039407380f70a7614dc0c4818102f205c40b482650a82150c29684ad0a6a0d2410b821104ba14fa296c00100160e3410c83930a72084429f815f04c6059c0b781770a5a05fa29bc0150006003c1938529032e0a2429b841d044914b6000800b002a000c007800500220c5c18c831b058a0aec192832706520af418e831f065e0e34010811d040e082c1078219023e048411c81230a4e046c0f881130a52065c0b4826b04ca086c0b0825d072e0e7c10b838909b607ac20a838b042a095c29681530426052c0a1813b0492090c096823d041a0eac112828903120a040c0822302f209dc1668271043e087416482d309061214024804b007914ee000800b0012000c00780070026001416282bb064e0af41e683cf071a008c0148219046607d4241804900a607140258059038600fc0208043008a013c15784a7036e0c2c1828545031206040bc817102d209942a085430a7607b41c98539042214fc0af826302ce09ac0b7821b04ee0e6410f83070929151600480150006003c0038013064e0f341e78529032e063c1448195044a066c2168421034208bc11582a5035a0a6229dc00100160054001800f000e004c0028011062e0b0c15d8327057a0f341c68017003a009408e8027005608640f0852703e2044c29481970322062c0c1817b095a0d241a881e70422122429f83330a6a085c12e826502d205c41398179043a0604249818903de0a24248822503e6107420c853b03ee13f229ac0110a4e046c1c485348a63000400580090006003c0038013000a004418b831906360aec192832706520af41e683cf063a0c7c197838d002e006c01482070416083c10c811f024208e409181e10a4e046408d8529032e06441b2839d03ca0cc41c8853103ea120c024804b007a01142538305090a0c2418382230506) (ReplayFast.packedGroup 5 0x4005838d0432149c0b482650a82150c29945278002002c00480150006003c0038013000a0b1415d8327057a0f2c1e683cf071a005c08e8029043208cc01d81e103be0ac40dc852703e2044c29481970322062c0c1817b02e614c40b8827302f209e410e81810312063c1448545032a0a3c11281b70336089c20e842d084214dc15781a1077e0ed4117822b03860a6410b82a7038a0a8412e81af0906099414d81f505c60b2413681a3045a087c10d8295072a0e5c114852f07d6029404d84ee8a670004005838d043214a4298816904ca0584299853f04ba085c1da8227051e063c0c4818102f214aa29fc0010016002400a8003001e001c009800500220c5c18c831b064a0c9c15e83cd079e0f4c18e831f065e0e3408e8039040e082c10782190466047c0908239024600ec0ef82b10372149c08d81f1022614a4298853f04220d7c1a4853901260304069810b014a033c078811100e201cc0418085015a03940838537044a14ec20984150856107c1b9840f045e142c115820d09960a9c11e83db07da04b41218133027205040a4815102ae0574130816502da05d40be8185050a14b4131825b042e0ed42708227040a0a3c14682870336061c0d0817f053205dc0d682a104de0a94116821d036e0bac17182af093e075c0e1452d858a059c135816f043605dc296818702fd14ee000800b0006003c18b831906360ca418e831f065e0e34103820b041e086408f81210472048c093812b048204c409b813f028e053c2948531042a130412983830766085c113825b051e098c1438167030e05bc0bf81768a6f00040058003001e0c5c18c831b064a0c7418f832f040e082c107811f024208e409183ab075a083410a823d04aa04b40a88243029204cc0a081388a5b00040058009002a000c007800700260044162832706520f341e783d3063a0c7c197838d002e0474119803b03c2077c15881b90a4e07c408985290a6208941438195051e066c11381a107661304209841508ae10ac20f840f045e142c11584cb054e0f5414c83ed07be13b427582a1045a0e641c782eb0a261332299c0010016000c0078011062e0c6418d8325064e0c7418f832f071a0474103820b041e086408f81210472048c093812b048204c409b813f028e053c293811b03e2044c2948531077e0e8c299822703120a3c0c081790a5614fc108835f069214e404980c1014a033c04180ad015e14b410a825304aa05440a48141027204cc121812d047a08341c183ab042e089412d828704c6061c0b3817f02ee05ba295c0010016002400a8003001e001c0098005062e0c6418d82c505760c9419382bd079a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x1000000000001000000000000201108010000081000000050400810181021260 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000001000000000000201108010000081000000050400810181021260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x56e)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x2220 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x83407b835b065a040c07e84bc8a5f00040058003001e0014008831706320c6c192831d063e0cbc1c6834b066e0dd400b801b023a00c401c82070416083c10c811f024208e40918127025609040988137027e051c0f08527023607c408983870a5e098c0af825502a209340a48141027204cc1238243042204b41a4823d098a083404980d301ee0d6c19680a501e2040c03f80e501fa136c26e84b707160dec102839d03ca0e44109830d0a6607f41848307044613dc140821f02fe09d2299c003001e0aec19484ab090a01ac03680648a5f001400882c505760af41a583dd023a00a4119852703e2044c0b3826b02de09c410d817704ee08740bf8187050e06541478295044e068c0d481ad05420a940db82af0386071424181f505920b8c10f822d072a0e5c23484f50a3201fc05280a28a6300040058015001e001c009800500220c5c18c831b058a0f341e783d3063a0c7c197838d06960cdc1ba8017023a0034103820b041e0864119811f024208e409181270256090401d81e103be0ac40dc8527023607c4089822b0a6208bc28f82a7011203b40d780a501e20a6c04680910126025c06d81a3095e142c0ce835b065a065c1448189030205e40b8816904ca14bc10b838709b612f41be84c50422091c09c81410292054412a815f04c6059c135816f043605dc1e0817f044e061c14782868a5f0004005800500220c5c18c831b058a0c7418f832f071a0d2c19b8017023a081c105820f0432047c09082390246049c095824103c2149c0f8811304b60974131825504d6054410d8149028204e4123821106920f5426345318002002c00a800700260c5c18c831b07960c7418f832f071a081c105820f0432047c09082390246049c09582410a4e046c29581a508660fcc2178229052e065c1448189030205e40b8816904ca14c410b825d04aa05440a481410272091c297836f042114c6000800b000a004415d82bd071a0d2c1ba83dd023a00a410c82330076077c15881b9036a149c08d81f102260e1c2978139028205240a8825502be098c0b3816f04e205dc13b821d02fe061c1438195051e0a5411381a3076a0a6c0d782a3036606dc15781c3038a120c0fa82c905c6087c11683ef08d2146426e80fb02060402297c0010016000c007800500220c5c18c831b064a0c7418f832f06960cdc1ba8017023a081c105820f023e048411c8123024e04ac12081e10a4e046c0f881130266091c1218211025a0d2411e84c5041a03041ad80cf015e1342296c0010016002400a8003001e001c009800500220c5c18c831b05760c9c15e83cb079a0f3c18e831f065e0e341a5837507ba047401482070416083c10c8233023e048411c8123024e04ac1208131026e04fc0a3814f0076149c08d81f10226129c022804b0092120c0fa852d045614bc22f842b07e608d410a8229056a094c157815d036e09840d98165035e05b414d8175034605f414a8185032a0a141438193051a061c149822702fe06840bb8275053205bc13782a102ce087413182c905c6096c10f822d042e0fbc2348387076a146426e80fb02060402297c0010016002400a800700260014008831706320c6c16283cf063a0c7c197838d06960f7408e82070416083c10c8233023e048411c8123024e04ac1208131026e04fc0a3814f0076077c15881b90a4e07c4089822f054e06bc14d81a3033a065c1448189030205e40b8852f02fe061c1438195051e066c11381a1053206b415082a5036e0abc15a823508ae08541298531042e096c131816704d605bc138821b04ee087416482e3043e08b42288395072e113c23c84f90a3201fc05280a28a63000400580150006003c002801106520c7418f833b06960dd400b811d03c2149c08d81f102260e1c22683b508ea137404b80e5021a0294078811100e201cc068810909820d6c1d784b70a0e0cc4190845d099914be000800b0006003c0028011062e0c6418d8325063a0c7c197838d06960cdc00b811d001a081c105820f0432047c090823902460784293811b03e2044c0bb816f02ce098c0af815902a6052c0a1813b0a5e0dcc10684af047a029c09680cf04860304124821106de0d24262452f8002002c001800f000e004c0028011062e0c6418d8327079a0f3c18e831f065e0e3419d834b066e005c08e82070416083c10c811f024208e40918127025609040988137027e051c0a781e10a4e046c0f88113042a1494129825502ba096c0a88261042e05240b28387089a05040b6826f027209d410e82470592084410f834908a20e5426284cd01260294039452d8002002c0048015000e004c0028011062e0c6418d82c507960f3c18e831f065e0e341a583dd023a081c105820f043208cc08f81210472048c093812b048204c409b813f028e053c01d852703e2044c214845b083e0fd41ec8425046a08541178229056a094c157815d036e09841528165035a05b40d48175034605f414a8185032a0a141438193051a061c149822702fe06840bb8275034e05bc137829f02ce09a410e826304360b24171825b043e08b410b8395072e11a427a851900fe0294051452b800e004c1e683cf046600ec0ef82b1037206d40d881ab053a06bc11582a707ea08ba294c009002a001c00983cf046600ec22c842d046a08bc15a82a5055e06da293c1170229) (ReplayFast.packedGroup 4 0x97c0b4826d04b2085c0b8821b04a20e1c0bc818103120a0c0c78195051e066c11381a107820ed414c84bf0a12136c0d68365073a079410281eb0a52084c111830b061a0c24299452d8002002c00480150006003c0038013000a004418b831906360c9419383cd079e0c7418f832f071a0d2c1ba800d040e082c10782190466047c0908239024600ec0ef82b10372149c08d82250a5a115418583050a561054215841f06e608bc115820d095e0a9c11e80a7035e04b4067829b0486030406381a3033a065c1448189030205e40b8816904ca14c410882490276050c0a5815302b2057c12e8263042e059c1c384db02de0ed40bb822702fe0a3c14381868a630014008834b066e005c08e81e10a4e046c0f8811306de0d24262452b8002002c00a8003001e001c009800500220c5c18c831b058a0c941e583cf063a0c7c197838d06960cdc00b811d040e082c10782190466047c09082390246049c0958241026204dc09f8147029e00ec0f081df056206e4293811b03e2044c29581a5042a094c0ae826102ca05b4298842907ea0f64212822f04520a9c14b8197051206240c0817902e205a4132852f042e096c12e826304aa059c135815102de086c0a48177028205fc09c81870266091c143824304220a3c096836f0692089c11e84c50782)) (q (ReplayFast.packedGroup 2 0xe400682070416083c10c8233023e048411c8123007607840ef82b10372149c08d852d0836107422c842d08420eac1d6822f045608342578215054e08f405381af025a033c14d8243017e030406380cb034614c40ce8211032e09240c8813b0316050c0c1814b02f6054c0b9825702d60584133826502c6) (ReplayFast.packedGroup 1 0x10016002400a8003001e001c009800500220c5c18c831b058a0c941e683cf063a0c7c197838d06960dd400b801b0042)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x1000000000001000000000000201208010000081000000050400810181021220 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000001000000000000201208010000081000000050400810181021220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x56e)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x2220 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x75c11a845f08b6115c226822f04561304154829b00e20a8c052809709c2081423b847b045a08c417984a08a6f001c00983cb079a0f3c0da81b10a56069414b822907b20fcc115822f05360a9c0d7452d87820ed4234852c8a6b001c00983cb079e0a8415182a7053608bc0d183f3052a08a2296c4dd0a0a043408881088a5300040058009002a000c007800700260014008831706320c6c15b82bb057a0f2c1e683cf081a0c7418f832f071a04740148207041608341078219023e048411c8123047a04b41218133027205040a481510076149c0f881130836107422c842d08420eb420b8529046a08bc1158215038a0ad412a8483037e057c0fa81b904c60a9c0b381af054205bc14d8177034605fc0ce8187032e06340c8818b030605ec0b9852d043a0b24171822d07ce14d41148295032a0a340c78227031214dc0c0821702f209740b8816904c914d600882c5023a149c0f8811307da14d4113828f031e06240c0817904ee05c410f826b072a0fbc10d84fb07d601fc28a80a5014514d6000800b058a0e3400b811d0432078429381f1022614dc10b825d04ca05a41368171043609e41e083eb043e0e541cb83ef09f613bc03f80a5013514de008852702360e1c1c483b508d21374283810d02220422296c0010016001c0098011062e0c6418d82c507960c7418f832f071a005c08e8207041608341078219023e048411c8123047a04b412181e10a4e046c0f881130a5a09cc0ca828f02d209ac14a822704ca086c114816104ba0f041e88257042e054c1c38385076a052c281814301ce04ec078824901a608441ea84c88a5f000c00783270a5e0892299c19b0a660682297c0010016002400a8003001e001c009800500220c5c18c831b056e0aec19482bd079a0f3c206831d063e0cbc1c6811d0052081c105820d041e086408f81210472048c11e812d048604cc09c8141029205440ab815d04c2059401d81df038206ec2938119023607c417c82bf022606b429781c50392120c24381f507b60bfc17e821d04de05dc0bf8187050e065429b81b9037e0ad411a845f08b6115c117822b042a1304154825500e206c40af80a5053a098c04b81a502ce067c138819902f20a2c0c0818b0312060c144817b032e0a44139819d044e05a40d18265053609741518217045a0e1c1c48385076a11a426e45378002002c003801300220f341e7838d023a086429381f1022606d40d8852b034a067c0cc828b0316060c0bd827302d2099429b822b0a6a08bc15381af05420a6c11681a307ce14c229bc0010016002400a8003001e001c0098011062e0c6418d832907960f3c18e831f065e0474103820b041a083c08f81210472048c11e812d048604cc09c814102920544293811b03e2044c20f83f507b20854260822f0452095403882a7052e097405282a1051e085c04b822d044e0e1c1c48385076a11a426e452f801200540038013079a0f3c20681c3037e06e4297822b08b60fd411a822f05660a940de81b68a5f0004005800700260f3c1c682190a6a08bc15282a7036e06bc0de829b0a5e068c132819d02d2065c0b8828902f206240c0452f8002002c0048015062e0c6418d840d063a0c7c197820704160834107811f024208e4091823d025a090c0998139028205240a88527023614bc1598387046a085c22b825d04aa085229ac0010016002400a80070026001418b831906360adc15e83cb081a0c7418f832f071a081c105820d041e086408f81210472048c11e812d048604cc09c81410292054401d852702320be415f845f08560fcc11a821504520ad412a81bf02be06e413181b502ce06c40b7852b02ee06940bf8297030e065c1438289032a062414a8181034605e414d8271035e08740d982fd036e121c0de81c9056514ce003801307960f340d48299034608ac14a83d9045114c6000800b002a003c003801300220c5c18c831b058a0f2c18e831f065e0e34103820b041a083c10c811f024208e4091823d025a090c0998139028205240a8815702ba0984293811b033a0a540cb828f04520a241138189030205e4138816704d2098c10d815f04b60fac12a8217042a0e241da8469082a137c28b8101020603ea297c0010016002400a8003001e0014008831706320c6c15b82bb06520af4206831d063e0cbc08e820704160834107811f024208e4091823d025a090c0998139028205240a885270232046c0f882f9057e044c15382a50a5e0a840db821d037a0bf41598487046a013422b8059042a1304029825500e2120c12e80a505c6085c04b822d07120e14226847709c114be0048015000e004c1e6840d054a14bc0db822b037a116c15982348a5f00040058009002a0c5c18c831b081a0c7418f832f071a081c105820d041e086408f81210472048c11e812d048604cc09c81410292054415382a5035e06dc14d81bd03460acc0ce8235032e115c1448215031209540c0815f02f2098c13881668a5b00040058003001e0c5c18c831b064e0c7418f832f071a081c105820d041e086408f81210472048c11e812d048604cc09c8141029205440c78287031208940c083ad02f20854138825502ce098c0af452b800e004c1e683cf03560a740d7822b054e0fd41174529801200540038013079e103422c842d046a08bc15982a5037a06da293c1170229) (q (ReplayFast.packedGroup 6 0x4c008831706320c6c15b82c5064e0f2c1e6831d063e0cbc1c68017023a0034103820b041a083c10c811f024208e4091823d025a090c0f08527023607c408985290a6606540c78189030205e40b8816904ca05842978539042e0e1c1c4853d02be098c0b3826b02de086c0bb817f030e06341438193051a08941138421075a0f041da822b042a0a6412b81a102a60a4c0a5822902860f4409d824904220d241ea84c50182034c07b810b019e03c40818111014e02b407280fd020e12bc26d84bf06fe0e4426583df09d514f6000800b0006003c008831706320c6c193831d063e0cbc1c68207041608341078219023e048411c8123047a04b41218133027205040a4815102ae0574130816502da05d40be81850a4e046c29485330a5e14e410b83870712095429e8215076a0eb41138225051a0a1229cc0010016000c007831706320c6c193831d063e0cbc1c68207041608341078219023e048411c8123047a04b41218133027205040a4815102ae14a42998195031e06240c0817902e205a4132825b04ba098c12a8167042a05bc1d68177044a05fc14381868a5f00040058011062e0c6418d831d063e0cbc1c6811d040e082c106820f0432047c0908239024608f409682430a4e07c408985290a6606540c78189030205e40b8816904ca0e141aa82170422097412481590276054c0a581428a5300040058003001e0014008831706320c6c193831d063e0cbc1c6811d040e082c106820f0432047c0908239024608f40968243026604e40a0814902a2055c0ae826102ca05b40ba817d030a149c0f88113035a14a4112852f050a0ce41998341068614e4113853b037e06e40da81b10a56069429b8197051206240c0817902e205a41328531070a0d5410b821104ba09240ac813b02a6052c0a145318002002c0048015001e001c009800500220c5c18c831b056e0aec15e83cf081a0c7418f832f071a005c08e8207041608341078219023e048411c8123047a04b41218133027205040a4815102ae0784293811b03e2044c298821704b614d412e8263045e056412a8167054a0a9c0a9821502de09c40db82a10296105422b8277043a06f40a1823502760acc12481c50422120c1af836f06920b2417184c5043e08b4049839507de029403984cc8a6f067429b81a28a6b00040058009002a001c009831706320c6c1e5831d063e0cbc1c68207041608341078219023e048411c8123047a04b41218133027205040a4815108560fcc10a822904aa0a5c12e819704ca0a240b4818902e206040bc45318002002c00480150006003c003801300220adc1628329079e103418e831f071a005c006821903c2149c08c811b070e0e2429883b5032e0a240c4818102f205c429a82350a7a057c131826b04360f04296822f08560fcc1fa84c100e202940468091012a025c05084af097a13741ae84690a22132a296c001000a0adc15d82bd00520a9415381b7054206f415981c5038e120c0fa852c8a7b00040058015001e004418b831906360c7418f832f002e0474103820b041a083c08f81210472048c11e812d048604cc09c8141029205440f08527023607c4089815904aa054c10a814b082a050c26d813b01ca0924078821101a60d7c1a484c48a5b000c00782c505760ca400b801b006207840b3826b04e2086c10e83c105c608b4296846903fa137424280e503ca03c406884be8a6b00040058009002a000c0078329063a0c7c22b85350982025c05280708a7700040058009002a000c007800700260014008831706320c6c15b82bb06520af41e683cf081a0c7418f832f071a04740148207041608341078219023e048411c8123047a04b41218133027205040a481510076077c0e081bb0a4e07c408981c3056a071411a848308be116c22b81f5045e08ac10a84c10552095403880a903620294067829d012e03240d2819f03320a2c0c5818302f605cc29d826504ba085c1c285348a770b1408e852703e2044c0b4826d02e209cc10d8279043a0b2410f839508a20e5c22784f88a6b004408e8527023607c408983870712113423a84e08a73004408e852703e2044c1468539042e0e1429a45398002002c0048015000e004c18b831906360f341e7840d063a0c7c197838d040e082c106820f0432047c0908239024608f40968243026604e40a0814902a2055c01d81df038206ec12d826302ce05bc0bb817f030e0a1c147819d034614dc0dc81bf056a08d422f845b08ae08bc1158215055209540d8825d053a09940d28169033e05c41488179051206240c045358002002c0048015000e004c0028011062e0c6418d82b705760af41e683cf07a6103418e831f065e0e3400b811d001a081c105820d041e086408f81210472048c11e812d048604cc09c8141029205440ab815d04c2059401d81e103be07040dd8527023607c40898387071214c41478287030e05fc0bb816f04de059c10e826302be056412a8153042a052c22b842b083e050c11a822f045604ec15a82a9054a09240df81b7042206e40de835f069214d415984c5038a024c0608483014a033c1718083014e02b4116850b095e0fb426545318002002c00480150006003c0038013000a0ca415e83cd079e103418e831f023a00e401d81df038206ec29381f1022606740d1853703720ab40df81c3056a) (ReplayFast.packedGroup 0 0x800b00120054001800f000e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x1000000000001000000000001201008020000081000000050400810191020220 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000001000000000001201008020000081000000050400810191020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x18325001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0xa0000000 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x7f40c5818302f605cc0b582670a7a15140b3826904c6086c12d852f042e07a42a08383070a113411884db080e039425e80f101a11516000800b0006003c003801300220c5c18c831b058a0c9c1e5831d063e0cbc1c6837307560474103820b041e085410c8225023e048411c8123024e04ac1208131026e04fc0a3814f04a6149c0f8811302de151410e827304e205e413c818103120a240cb8291052e089c11483b30a720b9410f8451072a14fc10d826b04c6096c2a48385042d14fe00b81e10a4e046c1ad83c1072e12f427c8091014a01fa2a4c0010016000c0078011062e0c6418d831d063e0cbc1b98017003e0474103820b041e085408f81210472048c093812b048204c409b813f028e053c12981e10a4e046c0f8835b06f2044c12d852f042e07a42a0844d08ea137c11880e5081203c406884bc8a73002c0088017023a0784293811b03e20d6c089822d07ce114c23c83ed0a3214e405180eb05a60294078821f00fe03441ca84f9072212da2a2c0010016000c00780070026004418b831906360f4c18e831f065e0e341b9811d040e082c10782150432047c09082390246049c0958241026204dc09f8147029e094c293811b03e20de408982c905c608b41f384530a8a098c12d8217070611dc26e809702020294081808301f6142c1f685188a8b000c007800700260044162832707960eac08e82250a4e07c408985450766089c1478291052e0a24114818907da06040bc827702e2087c135839504360e5c2a445458002002c001800f000e004c00882b905860c9c1e583ab002e00b411281e10a4e046408d835b0a8a14fc25e84b703f214c42a1839106420a5c118822906060fb42a4818104fe06241448291044e0f0c11082fb092d1526162817904ee05c410f826b09f2086c03f83eb014a028c28a45478002002c001800f063e0cbc1b985270232046c1b084ce8a7f000400580150006003c003801300220f4c18f832f071a0dcc08e85270232046c0f881130122034429f80a501e20d8403a8077010603ac267850b08960d941b383ed09ae11fc28c45458002002c001800f063e0cbc1b98017003e0784293811902360d6c0f485410462150c25e80910a7e02941b08075099d150e001800f058a0c9c1d582250812101c113821b052209ac1448171031206040bc45418a4e046417782f7091914fe000800b000e004c00883d3065e0e34293811b06b60de404880bf01a2029406780f1010602bc075850b07a20fb426884010a2914f6000800b0006003c18b831906360c7418f832f06e6081c105820f042a047c09082390246049c09582410a4e046408d8387080a0da41b8836f042e08c4108825f048e095c09c81410292093c10982f7091914ee000800b00120054001800f000e004c0028011056e0b0c16282bb064e0ca415e83cb081a0e341d58017023a00a4018800d0432089401d81e10a4e07c4089843308be0fcc217823504520ad415981bf038a071c0dc8483090a06d40fa81fd03620a8c14e81a5052e065c1478289044e06241d9818102f205c429d816f04e209dc10e82c905c6087c11683ef072a0f9c29e82630a6209ac10d839709f201fc0528099013602742748503078e139229ec0010016000c0078011062e0c6418d831d063e0cbc1b982070416083c10a811f024208e40918127025609040988137027e051c0a782530a4e046c1ad837902be096c12a821702a20e1c234814909ba05040638139019e091c057821106be134229dc0010016000c0078011062e0c6418d82c5063a0c7c197838d06e6005c103820b041e085410c811f024208e40918127025609040988137027e051c0a7825302ba09840f0852702360d6c1bc816704d2098c10d815f04b60f0412a821702a20e1c0a484bd028202fc09c80cf048e02bc108835f09a114e6001800f00220c9c1d58017023a08940f08527023607c41ad811303120a0c1448223032e0a441ce819d044e068c1d983c5053612e415180d1045a03c41f3845308f203ac28c453780120054001800f081a0dcc1d5801700760784293811b06b608d428f82b5011206fc05281b901220a9c25e81af07660a6c11381a3033a0a3a29ac009002a001c00983cb079a0f3c206803b0a6206740d1853304560a6c0d78535045e117c1f9823504520ad414b81bf034a06e414e81b5036114d60008003001e001415b82c5064e0af41d582250076077c0e081bb0a4e046417c82bf05520a9c0d881b9053a06fc0d281c3033e07240cc848705160bf40c5821d030609c40bd817904e60604135818904360a241e08291044d14ce0048015000e004c1e583cf081a00ec0ef81c10376116c1fa83d9046a08bc11482b505520a5c0df81b1034a06e429445318006003c1628327075608940cb828f0512089c0c483c10302086c0bc817104d514be000800b0006003c008831706320c6c18e831f065e0dcc00b811d040e082c1078215023e048411c8123024e04ac1208131026e04fc0a3814f04a60784293811b03e20d6c1bc811302be096c12a8217049a0e0c1c2821307160d9426d84b701ca03c4068452d800e004c1e583cd07e60fd4114822b052a0a6c0d1452b801200540038013079e10340d982a7036e08bc0de845f056608d2294c00700260f341e781ab053a06bc11582a707ea08ba293c1170229) (ReplayFast.packedGroup 6 0x4c409b813f028e053c12981e10a4e046c0f88379022614d4131815f04b6095410b8151089a052426d814101ca04e4078824701a608441af8349098914d6000800b0006003c003801300220c5c18c831b064e0f4c18e831f065e0e341b983ab002e081c105820f042a0864112811f024208e40918127025609040f0852702360d6c1bc816702de05dc0bf8187050e14d40cb828f0a620a2411384bd0312024406880fd03020294078810302f2020c07280f702e2142c0b483d104ca151c1088247027205040a4815104aa097410b847509b914d600080070026001400882b705760af41e5811d0052149c08d81f106f2044c0ce82970a5a068c11481b905360f440df82a30386071424181f50a6a034429d80f1042e039422684da8a6b00140088017003604740f08527023607c41ad8113097a12dc29a81e506660cf41a0853c8a7700040058003001e0c5c18c831b064e0c7418f832f071a0dcc1d582070416083c10a8219044a047c09082390246049c095824101a203f4078810301d603dc2a38211048e04e40a0814902a2095412e826502d205c4139817904f208740c085370312089c14882888a8f005c08e81e10a4e07c40898349098914de008811d0a4e07c408982c905c6087c116845108f20fb428c452f8002002c001800f000a004418b831906360adc15d8327057a0c7418f832f071a0dcc1d5811d040e082c10782150432089408f81210472048c093812b0482149c0f88113070a0f9c1aa82170422091c09c81410292054412a825d04ca05a40b8827302f208740c081890512065c0ce852d034606e414d81bf0546070c11681c505c6120a294c0010016002400a8003001e004418b831906360c9c206831d063e0cbc1c6837307560474103820b041e085410c8225023e048411c8123024e04ac120803b0a4e07c40898235056a06fc0dc81b5036214a40d2852d032e0a240c4818102f205c40b482650a5614bc1c28355042e084412e824704aa04e40a88149028114ae000800b0006003c18b831906360c9c18e831f065e0e341b983ab040e082c10782150432089408f81210472048c093812b048204c409b813f028e053c12983830766085c113825b051e098c1438167030e05bc0bf81768a5b001c00983cb079a0f3c0ce8533052e068c115822905360fcc0d782a7045d14be000800b002a000c00780070026004418b831906360c9c1e5831d063e0cbc1c683730756005c08e82070416083c10a8219044a047c09082390246049c095824103c2149c08d81f106b60de4089852f08660fcc2178229052e065c1448189030205e40b8852d04c6057c12a81510292050409c824704220d7c1a484d1098a02bc06780c08a5b00040058003001e001400882b705860b1415d8327057a0e341d580170052003411281e10a4e046c1ad837902ce09ac0b78271043605dc13b821d02fe061c1438195051e14c42968227097a06bc05f80fd0a56033c08181c5015602bc05880f9090613440fa82c9066e087c2618397078e1394274452f8002002c001800f000e004c00282b705760c9c15e83cb079e0e341d5802904320894117852f054e098c0d7816702de05dc0bf8187050e065429b83d90a8e08a40fa82950906068c0e281a9056606b40de81b7054914de0038013079a08ac14d853703460674298454780020054001800f000e004c00282b7058a0aec19382bd07960eac00b811d044a0784293811b03e20d6c089842907b210942998229032e14c414a8289097a068c0c480910352060405281ad02f209dc03f82a502e209c40db826b043a06f410d82b3038a120c164821f072a0e5c27a452f8002002c00a8003001e001c0098011062e0c6418d82c5064e0c7418f832f071a0dcc1d58017003e0474103820b041e085410c8225023e048411c8123024e04ac1208131026e04fc0a3814f04a6057413081e10a4e046408d81f106b60de4089815f04b614bc12a821703d205440a481410272091c108835f0692131404980c101a603dc05280cf01e2040c03a8089015e02e407280fd0a8e147c26e84bd09a20f6429983f708da146c1e183a7044e086c1478269050e05bc0c3817f02ed14f600480150006003c0038013064e0f341e7840d0756089401d81af036606dc0de853d030e0a1c29d822b08b60fd411a822f056a0a9c0df81b88a7b00040058009002a000c007800500220c5c18c831b058a103418e831f065e0e341b98017023a00e4103820b041e085410c811f024208e40918127025609040988137027e051c0a7825302ba09840b2816d02ea07842938119023607c417c835b06f2044c0bf827b02ee05bc137816704d20874131821b02be096c12a821702a20e0c1c383850292050409c824704220d7c1a484c501a603dc078810301ca03f426e84db097a081422683a7046a0884159830105f6076c254453b8002002c00480150006003c0038013000a004418b831906360adc16282bb064e0ca415e83cf081a0c7418f832f071a0dcc1d58017003e04740148031040e082c10782150432089408f81210472048c093812b048204c409b813f028e053c129815d04c200ec0f081df038206ec293811b03e20d6c1bc81130a7608bc15482a703620a8c0dc82ad053a06fc0d281c3056a067c0e281c7039a074411a81990906121422d828b03ea)) (q (ReplayFast.packedGroup 4 0x89408f81210472048c093812b048200ec293811b03e2044c294838706de085c1088247027205040a4815104aa0974132816902e205e40c081890512065c0ce8533034608ac14d853503620a8c14e81a5033e0a5c2968199052208a40dc828b044e06fc0c581c3056a060c0e2823502f609e4241817304e614bc0fa826d043a14dc10d82c90146087c052839508a20e5c227807f09f114d60048015000e004c1e7840d0076077c0e081bb036a0aa40dc822f037e117c15a82348a5300040058009002a000c007800700260014008831706320c6c15b82c505760c9c15e83cb079a0f3c18e831f065e0e341b983ab023a00a4103820b041e085410c8225023e048411c8123024e04ac1208131026e04fc0a3814f04a600ec0ef81c10376149c08c811b03e20be415f8379022614a422f845b045e08ac15481b1053a06940cf81990516062c0c1817b0a5e14d41c183b3065a14ac10b8227033a0a5c296825b0522068c11481b904c60a2414d83d1037e059c0c482a3038605bc0c081c5039205e413b848302e209c40fa826b043a086c17e82c905c6121c10f822d067211441f683eb0996145405680cf019914d6000800b0006003c008831706320c6c18e831f065e0e341b98017023a081c105820f042a086408f81210472048c093812b0482) (q (ReplayFast.packedGroup 1 0x2c00480150006003c0038013000a0c5c18c831b056e0b1415d8327057a0f2c1e6840d063a0c7c197838d06e60eac08e8029040e082c10782150432) (ReplayFast.packedGroup 0 0x2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x1000000000001000000000002201008020000081000000050400810191020220 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000001000000000002201008020000081000000050400810191020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x18325001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0xa0000000 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x54001800f000e004c19383cd079e111c222844300360894115822f03ca0cc429e81bf03720a9c0d7829b034606740cb8289031206040bc81710a82089c1d9853e8a8300040058009002a000c00780070026004418b831906360c9c1e5831d063e0cbc1c684470886110400b82070416083c10a8219044a047c09082390246049c0958241026204dc09f8147029e094c0ae826102ca05b40ba817d030a0a140f085270232046c21b828d051e0a541438229030e10f41e8817f02ee05bc0b3826302be09540a88149028204e41238211098a024c06080a5019e01d405784d106c2133a29fc0010016002400a8011062e0c6418d82c5063a0c7c197838d0882005c103820b041e085410c811f024208e40918127025609040988137027e051c0a7825303c2149c08d8437087214fc0528091012e12f41e0821b04d6098c12d821708de137229fc0010016002400a8007002600441e9831f065e0e3422384450882149c08c811b086e01d4041850b087610f41e8853f09a20d84267453f8002002c004801500220c5c18c831b058a0c7418f832f071a110400b82070416083c10a8219023e048411c8123024e04ac1208131026e04fc0a3814f04a60784293811b086e02bc06a80cf01e202fc07784bd0a420f04237821b042e09ac131825a8a7b002400a8003001e0aec19484610076149c08c811b03860ad40e381cd046a1214189848d06ae122a29dc009002a000c007800700260b1419383cd079e111c2228443044a08ac117803b03be07040dd82a903620a740d2819f0a4e0464148828f051206740c4828103460604111829b02f20bb40d78171054e09ac0dc82ad043606fc20381c304620734177848c8a7300040058009002a000c00780070026004418b831906360c9419483d3063a0c7c197838d088e11142218441002e0474103820b041e047c090823902460784293811b03e2044c10684c1047a01c4070812d014a03c4121809301b60924285821107a20d2426245378002002c00480150006003c0038013000a004418b831906360b141928327079a0f3c18e831f065e0e3422384450886110400b811d040e082c107821504320894115822f023e048411c8123024e04ac120803b03c2077c0e081bb055206c414e81a5033e0664145818b030605ec0b9816b04ce149c08d81f1086e044c1a5838506aa085c108825f048e095c09c81530282052c0a4814302a204ec12a824904ba090c132812d02d209b411e8171043608340bc835b030206241448291044e0f041d98439097a130c05f80cf015514d6000800b00120054001800f000e004c18b831906360c9c1e683cf063a0c7c197838d088e11142218441040e082c107821504320894115822f023e048411c8123024e04ac120803b03be0704293811902360e1c202836906de085c1088247027205040a4815104aa0974132816902e205e40c081890512065c0ce81a3053606bc15381b9055a06fc11881c305ee07342464533802e0784293811b06b60ecc25b452d8002002c0048015000e004c18b831906360f4c18e831f065e0e342238445002e0474103820b041e047c09082390246049c095824103c2149c08c811b03e2044c109852d049e0fec21e81490a1605040418139014a091c049821106921312298c009002a001415d82bd08c200ec0e182b5039608d41858305091114ae000800b00120054001800f000e004c00282b705760c9c15e83cd079e0e34223844508860864112822b045e00ec0ef81c103760aa40d8829d034a067c1478291033a0a240d18189053606040d78179054e05c413881b902d208740df8265038614ac0e282c9090514be000800b00120054001800f000e004c0028011062e0c6418d82b705760c9c15e83cd079e0c7418f832f071a111c22284430882005c103820b041e085410c8225045608bc08f81210472048c093812b048200ec0f081df038206ec15481b1053a06940cf81990516062c0c1817b0a4e046c21b80bf01fa033c08180bb01ee13141088247027205040a4815104aa0974132816902e209cc0bc821d0302062414481970522067411381a308720a6c29081af054611c4153822d03720b8c0df8483038a070a296c0010016002400a8003001e004418b831906360c9418e831f065e111c2208017023a081c105820f023e048411c8123024e04ac12081e10a4e046c0f884370226084c1278149028204e4099824704860844096835f069208f4262820d012603041ad80a5019e01d405784cf09a114ae000800b00120054008831706320c6c162831d063e0cbc1c68441002e0474103820b041e085410c811f024208e40918127025609040988137027e051c0a7825303c2149c08d81f10226096c12e826304aa059c1358151049a05bc10d8149042609dc0a0836506ce087c09c8395072e091c256821100de0d7c1aa80a501261312294c0010016002400a8003001e004415b8329063a0c7c2218441002e047400681e10a4e046408d81f1086e044c1c28529096e0d6c1ae84c100e202940468095012e12bc26d837f099514a6000800b00120054001800f000e004c008832907a60c7418f832f071a111c222844308820474293811b03e210dc0898091017e034405280cf01e201c403a8083015e0394260850b09b60d6c1e8838b099e1342293c1170229) (ReplayFast.packedGroup 5 0x8340bc818103120a0c1448223032e0a441d4819d052e089c0d18229076610e414d843b097206bc05f82a7019e06e415680bb037e08c429081c3056a14c417b820503ba08d41a184aa8a6f00040058009002a000c00780070026004415b832706520f341e783d3063a0c7c197838d088e11142218441023a003410a8219044a08ac117803b03be07040dd82a903620a740d2819f03320a2c0c5818302f605cc0b582670a4e046c0f88437022614dc29e84c10a7201c4070813b014a03c40a1808d012a025c06d814b095e142c0a9843b07a2095c265816104be0dfc132821702d2136c0b883b502f2089c0c082910512062229ec0010016002400a8003001e0c5c18c831b064e0c7418f832f071a110c220811d040e082c10782150432089408f81210472048c093812b048204c409b813f028e053c1298527023607c4089835b0a7a15041b283670a5e0e0c10b825b04c6059c0b7852b02ee0a1c0c3817e8a5f00040058009002a001c009801107a60cbc1c68447088a005c0f085270232046c21b84b7012202fc05280cf010602bc285843b087a0f4429784d1042e0d8429445418002002c00480150006003c003801300220c5c18c831b058a0c9c1e583cd079e0c7418f832f071a111c22284430882005c00d82070416083c10a8219044a08ac117811f024208e40918127025609040988137027e051c01d81e103be07040dd82a903620a740d2819f03320a2c0c5818302f605cc2938119023610dc2a08213049a09540af826302ce05bc0bb817f030e0a1c29584b7097a0e740f28533044e14fc1e08171043605e4136818104ca06240b0825d0512095c10b81970a5a11bc14b836109ba08a4063843d07a2033c05784d08a67002400a8003001e001c00982bb064e0ca41e683cf08c2111c2228443044a08ac117803b03be07040dd82a903620a740d2819f05220a3c144819d0502068c111829b035e0a9c0dc81bf03860ad40e38235060a0c24242452b87060ecc10b852b044d14f6000800b00120054001800f000e004c18b831906360b1419383cd079e0c7418f832f071a111c22284430882005c00f82070416083c10a8219044a08ac117811f024208e40918127025609040988137027e051c0a78253007607840ef81c103760aa40d8829d034a067c0f482d5058214f42a084b70a6612ec1c18227042e0a4412d828904c606240b3818102de05e40bb817102fe09ac0c3828104360a1c1d4853b059a088a2a0c0010016002400a8007002600441e9831f065e0e3422384450882149c08c811b086e024405f80a5019e01d404180af0a1610f41e884d106c2133a29ec00b0012)) (q (ReplayFast.packedGroup 2 0x90401d81e103be07040dd82a903620a740d2819f03320a2c0c5818302f605cc0b582670a4e046408d81f1086e044c29b8387080a0dac1fe837106de085c108825f048e095c09c81530282052c0a4814302a2093c09d82550426092412e82d50582090c1328535025a05a413682cd05a2079411e81710436) (q (ReplayFast.packedGroup 1 0xc9419383cb079a0f3c18e831f065e0e342308447088a110c22080170036047401c82070416083c10a8219044a08ac117811f024208e409181270256) (ReplayFast.packedGroup 0 0x2002c00480150006003c003801300220c5c18c831b058a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x2000000000001000000000000201008010000081000000050400810181020260 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000001000000000000201008010000081000000050400810181020260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x4843f0029)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x2000000000000000000000000000000020000000000000000000000000000000 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x441e9838d0646047401380350432149c0f88113068a0d4c1c08533012e039408080a501e2040c039808501a603d426684c5096a080410882490276050c0a5815302b2057c131816702de05dc0bf8187050e0a3c294822703e60fa428945378012005401d81df037e0ac415a8233081a08d2296c0110646047429381f102260d4c0498097098a14cc10882170492097c09d82570286054c0a545398002002c00a8003001e001c009801106520f2c18e831f071a047410c8527023607c408983530a6a06940cf8215098214e40388105027602940888143012e043c0a5815304ae058412f8265042e05a41c083890a6613740b8844d02f206040c48289032e0a4414b8227045211bc1ec851e8a6300040058009002a000c00780070026004419283d3065e0e34191811d005e00dc293811b03e2044c1a2835306f20d6c195833506e612c404780bd01be029406780f100ea020c0438089011602ac05680af016603442618531096e12f40fd850b073a14b4268844908160ffc201851f0a02132c22a846507920dfc1f1852304061472296c00100160c7c19785270232046c1b084ce8a8300040058009002a001c009801107960e34191811d0432149c08d81f102260d141a98535034a10cc21583f3085e08541148297032e0a240c4818102f205c40b4826502c2095c0a9814b028604ec29c837906b60cac19a84d1096202bc06780bc8a7300040058003001e004418b831906360c94194831d063e0cbc191811d040e082c107811f024208e4091852703e2044c1a9820d098208f4038812d014a090c0498249098a084229ac009002a001c00983cd079e00ec0ef81ab035e14d4117844708be0fd4115829d036206d40dc81bf05620ad4119840d046914fe000800b002a000c00780070026004418b831906360c941938329079e0c7418f832f071a0c8c00f811d040e082c1078219023e048411c81230a4e07c4089835303d20d941b3853f041a08f40968243026604e40a0814902a214e420a838b0896085410b825504ba09940b4817102f206040c4818f0a8214ec11284c100e202a405280cf012603142628211049204ec0a1814b02a6095c12f826702d605cc0bd818303160a2c0cc819f034a06ac0d78535045e10d421784d48a6b002400a800700260f3401d81df038206ec15482a70a6a06c40dc840d053a0ac41158445046514ee0048015000e004c1e683cf0076077c0e081bb085a108429e822f0456069415481b105391506000800b000e004c00883d3071a0c8c011811d0432149c0f88113068a0d4c0cb828f0322089c0c583b1030605ec0b9816b04ce097c12b81530296050c09d82490422131404980d301ee0294078810300de01ec06f80fd095a12d425f81ed074a0eec1e284e68a7b002400a803b033a14ac0d181b90a7a06fc20682b5046914e6000800b00120054001800f000e004c1e683cf071a086401d81df038206ec29c82170a8211642168421075a08bc1158215055209540d8825d053a09940d2816902e205e40c08189031e14ec0ce852b034606e429e81bf081a0ad411a45418002002c00480150006003c0038013064e0f341e7838d043200ec0ef81c1037608942a083b1044e14b4215841f082208bc1158537055209940d88169053a05c40d28179033e06041488289031114b6000800b002a000c00780070026004419483cd079e0c7418f838d023a086401d81df038206ec29381f102260d141a9821509820954054825d019e099406180c502d2134c0b8842f02f208bc0c082a9031206c41448291033e069414e822b0852108c26645418002002c00a8003001e0ca418e831f0a4e046408d854109a610441b184c10a5a01c405280908a8300040058009002a000c00780070026001400882c306520f2c1e9831d063e0cbc1c68323023a00d400685270232046c0f88113068a0d4c03b80c501ae03fc05280cf01e2040c04780910132027c05480b501c603a407984b5096212fc29684c1095a0cec1ee83a507360fe422b842b083e1334271850b04020f9428683f10a2514fe0088323023a149c08d81f102260d141a9835b06560cd429684b101a203c406f453d801200540038013079a0f3c01d81df088610b42108233045e08ac158829b03720a9c0d7453b8002002c008838d0646047410c85270232046c0f8811306a6065c1478191044e062c1d8818302f605cc0b5826704be095c0a9814b028604ec1248211098a024c07b80a5020601dc07e84d306c614b229cc5270232046c1c08533012e039405280f100ee034426983630a5914de0088323023a149c0f8811306a60d941b384d300ee02940498097098a14cc10882170492097409d81590286054c0a54535801200540038013079a00ec0ef81c103760aa415381b103720a740df822b056a116c11a453380220474293811b03e2044c1a983810712136a297c52702360dc429782128a6300540098011023a149c0f8811306a6109c21184ca8a5f0004005831706320c6c18e831f065e081c105820f023e048411c8123024e04ac120852702360e1c1b782170422097c12382570272093c0a481408a5b0c8c293811b06e20d9425b452b800e004c1e583cd079e067414b81a304520f641f9822b045e0a6c15381ae8a53065c1478289044e06241dd818104ee087a293c1170229) (ReplayFast.packedGroup 6 0x2c00480150006003c18b831906360c9c18e831f065e0e34103820b041e086408f81210472048c093812b0482149c08d8535034a14fc1c3836f042e08441238139028205240a8815704b6098c0b3816f02ee05fc0c38541031206040bc817102d2099412e8255042a11041d68537044a06e4143852b051d1506001800f064e14d40d2818f05120a3c29e82248a7f00040058009002a000c007800700260014008831706320c6c161832507960f341e783d3063a0c7c197838d06460084011811d005200b40198039001a081c105820f0432047c09082390246149c08c811b03e2044c1a283530a7e150420d841d08861164216842107560eb429d8537045e08ac1068215032e06e4153823d032204b40c58243030604cc0bd813902e605040b5814904ce05440b1825504b2057c131816702de05dc0bf8187031a14c40f5837d0a5a0e041c485290296050c09d82490422131404980c101a603dc05280cf01e2040c0378083016202dc06f80e501fa142c25a84b109ba07d41ee82050a8605c4138816904d60874132816104ae093c10982d50a72089c146828f0336063c0d08281053206b415281b7037a14cc0e681cf0a8a12b425f84b703da0e940fc839b07f2086c24784e303fe14322a2c01b0a4e046408d839d03ca088c176848d06ae122a29cc0010016001c009800505860f2c1c68323003600cc00685270232046c1f483bb0772118c10d84bd097e0e6c1fc839d03ca138c28681ff0a7209dc10f82df058e0b5c2a282230502063c0ca819b03420a640d682a1054a08b40db82e1093a06f40eb85328a8b000c007800700260ca41e982ed05a6126c242805d00c6017a29cc0010586060413f8189050608840c78223059e065416c819b091e068402d829900c606b41508061054a0aac29c45438006003c1948323003605e413c818103120a0c0c78195051e066c11381a10776118c14c821f097e06b4163839d03ca0a9411181b705a606f429981c7090914a6000800b00220e34191811d005a086429381f102260d141a9815304a2095c109816104ca05a4136817104e605e413c821d03020624141818f032a0a3c0cd822703420a640d682a1054a06dc15581bd0a66074c0eb853909ba04040868103022203d408484b50a120eec1dc81f9078a087c10d822305ae0bb416682d3093114e60028039040a11ac2348231045a0bcc17582e105d21282299c009002a070c15982af046a1034119452d8006003c00883290646047429381f102260d4c10b84d904be01e412b80a502a6024c0a584c50286084409d82488a63000400580070026001400883d3071a0c8c08e82190a4e07c4089834506a614c429680a500e60214299821704ba097c132825702d2054c0b8814b02f2050c0c0813b031209240c78211032a0a3c262819b044e034c0d083b101e20a6406f82a1096a12c41f483bb067608b426682eb0a2514ce000800b000e004c002801107a60e34191811d006a086429381f102260d141a983810a66039408080f10206034c07a84c5096a12c4108833b0492133409d82010286052c0a9825702c209940b4817102f206040c4818f051e089c1f483bb0a2514c6000800b000e004c002801105860f2c1e9832f071a0c8c08e8033001a08642938119023607c4089834506a60d241988211049204ec0a1814b02a6095c0b0825f04ca085c0b483810a6605c404b80c701ca04040bc80a5019e03c40818181010602c405b80d101ba03d40c4850b097e12dc25a84b1031e0e6c1fc83dd051e089c1e0840907d2138c28681ff0a1d1506000800b00120054001800f000e004c008831706320c6c193832907960c7418f832f071a0474103820b041e086408f81210472048c093812b0482149c08d81f1022614d40d2819f03320894145818b030605ec0b9816b04ce15041a4837d066208441238139028205240a88531086610ac1f9842f042a08a412a8297032e0a240c4818102f205c40b4826504ba085c1c48533012e031c05280cf00e202bc260835b09a114c6000800b0006003c0038013062e0c6418d832506520f3c18e831f065e0e34103820b041e086408f81210472048c1178531041a08f40968243049204ec0a1814b02a605640af826302ce05bc0bb817f030e0a1c0ca819b034214e410a84c104ae01c412f80a5042e025c29945398002002c0048015000e004c002801105860f2c1e683d3071a0c8c08e800d0432149c08c811b03e2044c1a283530a6a06942208457083e14dc11581b905320a9c29582a1035e065c147829b0512089c0d1818907620a540c0822902f205c40b4826b04ca097410b8533018e039408080cf01e2040c05880b701a2037407a84bf096e12d425883c3078210241fc83e907ba138c10d850d045a0b9c28745418002002c00480150006003c003801300220c5c18c831b064a0f4c18e831f065e0e34191811d006a081c105820f0432047c09082390246149c0f88113068a0d4c29a81a50a8214c4106823d025a090c0998139028205240a881570a7210542208457083e103c29b81b90a56065c1448189030205e40b8816904ca14a410b825b04ba098c0ac816702a605bc0a58177028605fc09d818704920a1c108828f098a089c04980d3076202940788073010a037c26684b504020fa41dd85128a53000400580070026)) (q (ReplayFast.packedGroup 4 0xf2c1e683cf071a0c8c08e82190076077c0e081bb0a4e046408d81f102260d141a98535034a067c0cc853f080a0da41b583710a82089c1d8853b033a14ac14b853d034606e41568229044a06fc11883d907e60a2c0e182b5045608bc0c58283039a077411a829b0552060c185830506220a8c0bd817302d6099c29782d50a8a123416682d1044612ac1e28315097208b406883e901e2037c25a453b8002002c00480150006003c008831706320c6c1928327063a0c7c197838d06460474103820b041e086408f81210472048c093812b048200ec0ef81c10a4e046408d81f102260d141a98535034a067c0cc853f070e10141b4836b06e20dbc10b8211048e04e40a0814902a2150411383b108b2115c1128215051609540c5825d030609940bd816902e605c40b5817904ce060412f852f03120a0c12b82d505820a240a98197029614ac0a181b9055a04ec0df82310492070c17b8243039a04b42a2848d047a0b341068223066a0f1425884b901be03c406845418002002c00480150006003c18b831906360c9c18e831f065e0e34103820b041e086408f81210472048c093812b0482149c08d8535034a067c29f838706de085c1088247027205040a481510522150422c8457044a08541448255031209740c0826502f205c40b445418002) (q (ReplayFast.packedGroup 3 0x149c08d853f070e0dbc10b8211048e04e40a0814902a214d40c4818102f205c40b4826504ba056412a8153042a052c1b98143041a04ec11e8249048604b229ac009002a000c00783270a6a069429d8541042a11041d68537044a06e4144852b032d1506000800b0006003c18b831906360c94193831d063e0cbc1c682070416083c10c811f024208e4091812702560904293811b0a7e0e1c1b782170422091c09c81410292054412a825d04ca05a40b88179030215040cb81910512062c1128183075605ec1068173047a05ac09682670486097c12482570276054c0a581428a8300040058003001e001c0098011064e) (ReplayFast.packedGroup 1 0x800b0006003c18b831906360c9418e831f065e0e34103820b041e086408f81210472048c093812b0482))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x1000000000100202008000000081000000050400810181010260 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000100202008000000081000000050400810181010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0xa0afc08c81170229)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x2000000020 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000020 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
set_option maxRecDepth 65536 in
private def pr_13 : ReplayFast.Prog := (q (ReplayFast.packedGroup 4 0xc7c197838d06460d3419b811d0076077c293811b03e20f440898345045e14a429581af054e06e40df82b1056a08d42068233088a110c220850b0106036c05280f1011e0384258832b098114ae000800b00120054001800f000e004c0028011062e0c6418d8325064e0ca41e5831d063e0cbc1c68323069a0cdc08e82070416083c10c811f024208e40918127025609042938119023607c41ae835f07a20db4089821104520d141238139028205240a881ab034a0a5c0cb852b0842107c1128215051209540c4815f0302098c0bc816702e205bc0b4817704ca05fc12e8187042e0a1c1c08389051e12c4113808f017a037c07a80a5019e03c408180710156034408084c1097a137423284c28a570004005800700260014008831706320c6c1e583cd07a60c7418f832f071a0c8c1a68337023a081c105820f0432047c09082390246049c09582410a4e046c0f8835f07a2044c1088229068a091c09c8141029205440ab822b0a160a6c04181a3014a0a5404784b309620edc1c08227042e0a3412d818d04c6061c0b3817f02ee05ba294c0010016002400a8003001e001c009800500220ca41e9831d063e0cbc1c68323069a0cdc08e8527023607c41e88113068a116c22c84570a16020c06d80a501e2023c07084b106561302293c1170229) (q (ReplayFast.packedGroup 3 0x14a4223845f07ea08ac2958297034a0a740d881b5037206fc15882b50466103411a452b8002002c00480150006003c0028011062e0c6418d8325064e0ca418e831f065e0e34191834d066e0474103820b041e086408f81210472048c093812b0482149c08c811b03e20d741af836d022608441a28247027205040a481510a5210b42158225042a09540af826302ce05bc0bb817f030e0a1c0cb828f0512089c0c483b1030212c40bc808f017a037c07a8171014a033c078810302d201c405580d10202099426084bd04ba0de4261821708ca1372294c0010016002400a8003001e001c009800500220ca41e783d3063a) (ReplayFast.packedGroup 0 0x120054003801300220f2c1e6803b03be149c08d83d10452)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_13 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_13).2 = 0x1000000000200202008000000081000000050400010081010020 := by rfl
theorem last_13 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000200202008000000081000000050400010081010020 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_13 ok_13
set_option maxRecDepth 65536 in
private def pr_14 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0xa0afc08c81170229)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_14 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_14).2 = 0x2000000020 := by rfl
theorem last_14 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000020 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_14 ok_14
set_option maxRecDepth 65536 in
private def pr_15 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1903c5)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_15 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_15).2 = 0x2000000000000000000000000000000020000 := by rfl
theorem last_15 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_15 ok_15
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have c0 := Reuse27.link hp orient incl fit
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b4 : plus l z d 4 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j1.mpr trivial)
  have b3 : plus l z d 3 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b12 : plus l z d 12 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j4.mpr trivial)
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b48 : plus l z d 48 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j8.mpr trivial)
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b15 : plus l z d 15 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
  have b16 : plus l z d 16 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b32 : plus l z d 32 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
  by_cases h_72 : (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1)
  ·
    have b72 : plus l z d 72 = true := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 7 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact eq.mpr (h_72)
    by_cases h_8 : (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1)
    ·
      have b8 : plus l z d 8 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 7 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_8)
      exact peel_all [17,145] _ (Reuse27.last_15 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b8,b72]) rfl
    ·
      have b8 : plus l z d 8 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 7 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
      by_cases h_82 : (∃ i,(z i).2.val=17 ∧ (z i).1≠(z 0).1)
      ·
        have b82 : plus l z d 82 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 82 = true ↔ (∃ i,(z i).2.val=17 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 17 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_82)
        by_cases h_18 : (∃ i,(z i).2.val=17 ∧ (z i).1=(z 0).1)
        ·
          have b18 : plus l z d 18 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 18 = true ↔ (∃ i,(z i).2.val=17 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 17 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_18)
          exact peel_all [5,37] _ (Reuse27.last_14 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b2,b18]) rfl
        ·
          have b18 : plus l z d 18 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 18 = true ↔ (∃ i,(z i).2.val=17 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 17 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_18) (eq.mp a))
          exact peel_all [5,16,24,31,40,58,64,66,96,103,135,145,153,165,204] _ (Reuse27.last_13 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b8,b12,b15,b20,b29,b32,b33,b48,b51,b67,b72,b76,b82,b102]) rfl
      ·
        have b82 : plus l z d 82 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 82 = true ↔ (∃ i,(z i).2.val=17 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 17 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_82) (eq.mp a))
        by_cases h_18 : (∃ i,(z i).2.val=17 ∧ (z i).1=(z 0).1)
        ·
          have b18 : plus l z d 18 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 18 = true ↔ (∃ i,(z i).2.val=17 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 17 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_18)
          exact peel_all [5,37] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b2,b18]) rfl
        ·
          have b18 : plus l z d 18 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 18 = true ↔ (∃ i,(z i).2.val=17 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 17 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_18) (eq.mp a))
          exact peel_all [5,6,9,16,24,31,32,40,47,58,64,66,96,103,135,145,153,164,204] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b16,b20,b23,b29,b32,b33,b48,b51,b67,b72,b76,b82,b102]) rfl
  ·
    have b72 : plus l z d 72 = false := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 7 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact Bool.eq_false_iff.mpr (fun a => (h_72) (eq.mp a))
    by_cases h_8 : (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1)
    ·
      have b8 : plus l z d 8 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 7 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_8)
      by_cases h_126 : (∃ i,(z i).2.val=61 ∧ (z i).1≠(z 0).1)
      ·
        have b126 : plus l z d 126 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 126 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 61 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_126)
        by_cases h_62 : (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1)
        ·
          have b62 : plus l z d 62 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 61 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_62)
          exact peel_all [125,253] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b62,b126]) rfl
        ·
          have b62 : plus l z d 62 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 61 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_62) (eq.mp a))
          exact peel_all [5,6,9,17,24,31,32,40,47,58,64,66,96,103,124,135,144,153,204,253] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b16,b20,b23,b29,b32,b33,b48,b51,b62,b67,b72,b76,b102,b126]) rfl
      ·
        have b126 : plus l z d 126 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 126 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 61 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_126) (eq.mp a))
        by_cases h_62 : (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1)
        ·
          have b62 : plus l z d 62 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 61 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_62)
          by_cases h_78 : (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1)
          ·
            have b78 : plus l z d 78 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 13 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_78)
            by_cases h_14 : (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1)
            ·
              have b14 : plus l z d 14 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 13 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_14)
              exact peel_all [29,31] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b15]) rfl
            ·
              have b14 : plus l z d 14 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 13 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
              exact peel_all [5,9,17,24,28,31,32,40,47,58,64,66,96,103,125,135,144,153,157,204,252] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12,b14,b15,b16,b20,b23,b29,b32,b33,b48,b51,b62,b67,b72,b76,b78,b102,b126]) rfl
          ·
            have b78 : plus l z d 78 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 13 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_78) (eq.mp a))
            by_cases h_14 : (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1)
            ·
              have b14 : plus l z d 14 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 13 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_14)
              exact peel_all [29,31] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b15]) rfl
            ·
              have b14 : plus l z d 14 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 13 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
              exact peel_all [5,9,17,24,28,31,32,40,47,58,64,66,96,103,125,135,144,153,156,204,252] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12,b14,b15,b16,b20,b23,b29,b32,b33,b48,b51,b62,b67,b72,b76,b78,b102,b126]) rfl
        ·
          have b62 : plus l z d 62 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 61 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_62) (eq.mp a))
          by_cases h_70 : (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1)
          ·
            have b70 : plus l z d 70 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 5 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_70)
            by_cases h_6 : (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1)
            ·
              have b6 : plus l z d 6 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 5 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_6)
              exact peel_all [5,9,13] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b2,b4,b6]) rfl
            ·
              have b6 : plus l z d 6 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 5 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
              exact peel_all [5,9,12,17,24,31,32,40,47,58,64,66,96,103,124,135,141,144,153,204,252] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b6,b8,b12,b15,b16,b20,b23,b29,b32,b33,b48,b51,b62,b67,b70,b72,b76,b102,b126]) rfl
          ·
            have b70 : plus l z d 70 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 5 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_70) (eq.mp a))
            by_cases h_6 : (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1)
            ·
              have b6 : plus l z d 6 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 5 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_6)
              exact peel_all [5,9,13] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b2,b4,b6]) rfl
            ·
              have b6 : plus l z d 6 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 5 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
              exact peel_all [5,6,9,12,17,24,31,32,40,47,58,64,66,96,103,124,135,140,144,153,204,252] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b6,b8,b12,b15,b16,b20,b23,b29,b32,b33,b48,b51,b62,b67,b70,b72,b76,b102,b126]) rfl
    ·
      have b8 : plus l z d 8 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 7 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
      exact peel_all [5,6,9,16,24,31,40,47,58,64,66,96,103,135,144,153,204] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b20,b23,b29,b32,b33,b48,b51,b67,b72,b76,b102]) rfl

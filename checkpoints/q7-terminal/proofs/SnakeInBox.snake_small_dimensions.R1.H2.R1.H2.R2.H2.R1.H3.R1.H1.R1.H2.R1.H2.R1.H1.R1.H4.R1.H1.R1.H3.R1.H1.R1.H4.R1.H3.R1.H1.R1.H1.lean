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
theorem chooseC (h : Labels f idx p m) (hm : 0<m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : i<m) (hj : j<m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : i<m) :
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4211067) (leaf 4522433)) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (.fork (leaf 4489617) (leaf 138003676356763)) (.fork (leaf 4325663) (leaf 59929625501773))) (.fork (.fork (leaf 121506572230805) (leaf 466329117457)) (.fork (leaf 131404458746023) (leaf 66526426882121))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 1163737994057486516208356474966)) (.fork (leaf 85214231748627) (leaf 16084282273381965851))) (.fork (.fork (leaf 128108474212521) (leaf 56007327)) (.fork (leaf 136902151184565) (leaf 44562194537)))) (.fork (.fork (.fork (leaf 68723570810925) (leaf 56628540203047)) (.fork (leaf 57842559) (leaf 130303738880045))) (.fork (.fork (leaf 141304224768221) (leaf 123709890961621)) (.fork (leaf 70927023824959) (leaf 4506053))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52615184480) (.fork (leaf 118209782161559) (leaf 55597677))) (.fork (.fork (leaf 42548682827) (leaf 1228109365533442170262822191216)) (.fork (leaf 97318524526761) (leaf 16404059292234702979)))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 86322065858587)) (.fork (leaf 462973264647) (leaf 140200551768223))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)) (.fork (leaf 931005867666333557036501762136) (leaf 4588023))))) :=
  ⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(monoC true 16 5 (by decide))⟩⟩,⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 138005018271867)) (.fork (leaf 130303738617901) (leaf 121510599237829))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 4473269) (leaf 52232641437727)))) (.fork (.fork (.fork (leaf 41206341687) (leaf 434381398715)) (.fork (leaf 4292977) (leaf 105014166282395))) (.fork (.fork (leaf 141304358904001) (leaf 87421576536091)) (.fork (leaf 59930162339885) (leaf 141303956250857))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 2 4 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56318661) (.fork (leaf 103915996946589) (leaf 689))) (.fork (.fork (leaf 123709890961569) (leaf 113811198713999)) (.fork (leaf 124806583574659) (leaf 475457037097)))) (.fork (.fork (.fork (leaf 4588029) (leaf 54225993848)) (.fork (leaf 135804115935383) (leaf 55794309))) (.fork (.fork (leaf 43433863667727) (leaf 4407735)) (.fork (leaf 43219853397) (leaf 1183547452574598831010953281630))))) :=
  ⟨⟨⟨(monoC true 20 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 66528440279127)) (.fork (leaf 138005018599635) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 38118957065) (leaf 4473219)) (.fork (leaf 4538825) (leaf 120409073868827)))) (.fork (.fork (.fork (leaf 56728311) (leaf 125909316427875)) (.fork (leaf 54860307) (leaf 123709085524113))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 58384713)) (.fork (leaf 139105066770555) (leaf 4407763))))) :=
  ⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 35 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 130307766132963)) (.fork (leaf 85222285795459) (leaf 452503003883))) (.fork (.fork (leaf 123709890928797) (leaf 911196409186092210184163819568)) (.fork (leaf 467537224469) (leaf 1163737994057491022557568614486)))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 460020114175)) (.fork (leaf 673) (leaf 4571533))) (.fork (.fork (leaf 54139323) (leaf 1143928535577249675705230409806)) (.fork (leaf 44535523155985) (leaf 140204444672183))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 89618989211651) (leaf 4506029)) (.fork (leaf 4424189) (leaf 62129454227529))) (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579)) (.fork (leaf 25840603766799) (leaf 42817151055)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 53598585)) (.fork (leaf 4506097) (leaf 470893077275))) (.fork (.fork (leaf 132503030833321) (leaf 67626072629275)) (.fork (leaf 99509627953203) (leaf 136903762026649))))) :=
  ⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 107213323526147) (.fork (leaf 4243787) (leaf 4424173))) (.fork (.fork (leaf 102815008776219) (leaf 141304358510783)) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (.fork (leaf 4489723) (leaf 51809779796)) (.fork (leaf 56630687899719) (leaf 55450203))) (.fork (.fork (leaf 42145980485) (leaf 435992208065)) (.fork (leaf 132507057856721) (leaf 122606218076303))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 3 7 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57285435) (leaf 4407727)) (.fork (leaf 851768032564776548909739212824) (leaf 141304224686273))) (.fork (.fork (leaf 62125695672337) (leaf 4456857)) (.fork (leaf 56367819) (leaf 106115691307167)))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 54352341)) (.fork (leaf 4587983) (leaf 62127843418129))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333)) (.fork (leaf 140204578889951) (leaf 15976165094388424707))))) :=
  ⟨⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571543) (.fork (leaf 106115288719541) (leaf 43756789853))) (.fork (.fork (leaf 4407775) (leaf 94018647187587)) (.fork (leaf 53926305) (leaf 139104664330421)))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 4571523)) (.fork (leaf 4538779) (leaf 48453926946))) (.fork (.fork (leaf 55530505183301) (leaf 129207851573347)) (.fork (leaf 450892194535) (leaf 58384741))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 4 (by decide +kernel)),(endC h 49 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4571561) (leaf 139105067229307)) (.fork (leaf 1153833264669805403740172337234) (leaf 47832447049751))) (.fork (.fork (leaf 4571585) (leaf 49796268086)) (.fork (leaf 4506083) (leaf 4538769)))) (.fork (.fork (.fork (leaf 55220799) (leaf 134702591025205)) (.fork (leaf 138003407790235) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 136905372803241)) (.fork (leaf 136901614280873) (leaf 44964896879))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 4424109) (leaf 96210421899303))) (.fork (.fork (leaf 4440533) (leaf 4587973)) (.fork (leaf 55614063) (leaf 140202833862871)))) (.fork (.fork (.fork (leaf 53565813) (leaf 4424177)) (.fork (leaf 57465681) (leaf 132503030849709))) (.fork (.fork (leaf 67626206978075) (leaf 123709622493337)) (.fork (leaf 107211712913411) (leaf 1129066605497276867736515969096))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 16480603444543774819) (leaf 817101480593356629586108497930)) (.fork (leaf 120407060602907) (leaf 56548065))) (.fork (.fork (leaf 54663675) (leaf 123709085573265)) (.fork (leaf 4276601) (leaf 1252872095844639916863203786938)))) (.fork (.fork (.fork (leaf 4243837) (leaf 1119166711812874212685653246020)) (.fork (leaf 51407077454) (leaf 47834058006599))) (.fork (.fork (leaf 453979579121) (leaf 42334217707533)) (.fork (leaf 53205321) (leaf 4358513))))) :=
  ⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 141304224751841)) (.fork (leaf 4473321) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 106115691372719) (leaf 42686259806)) (.fork (leaf 444985893593) (leaf 44535388905489)))) (.fork (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 100617059377319)) (.fork (leaf 58203051) (leaf 1124119076801860423673539772486))) (.fork (.fork (leaf 132506789404841) (leaf 4473239)) (.fork (leaf 457201197817) (leaf 4522423))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 647) (leaf 55528894341157)) (.fork (leaf 827006209980988204657079271438) (leaf 136905641205941))) (.fork (.fork (leaf 106113677861009) (leaf 57662313)) (.fork (leaf 575) (leaf 4530727)))) (.fork (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 140203907735727)) (.fork (leaf 4440475) (leaf 464852542219))) (.fork (.fork (leaf 99515801968661) (leaf 48051224604)) (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233119323) (.fork (leaf 4243795) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 58384725)) (.fork (leaf 140204578660475) (leaf 4522451)))) (.fork (.fork (.fork (leaf 70926889607261) (leaf 50601672770)) (.fork (leaf 51132995575877) (leaf 134706081079523))) (.fork (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100)) (.fork (leaf 4972718) (leaf 139103322218653))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53008689) (leaf 911196409186092210184164016208)) (.fork (leaf 57105189) (leaf 131403384741935))) (.fork (.fork (leaf 141304358969569) (leaf 4407767)) (.fork (leaf 68727060930605) (leaf 15940171481205268579)))) (.fork (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 56187573)) (.fork (leaf 138001260109979) (leaf 45636067449))) (.fork (.fork (leaf 69823216672815) (leaf 443643552467)) (.fork (leaf 1143928535577249675705230868558) (leaf 124805644050563))))) :=
  ⟨⟨⟨⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(monoC true 19 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 4489725))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 128106594902153) (leaf 69827109511271)))) (.fork (.fork (.fork (leaf 4588017) (leaf 88521223381137)) (.fork (leaf 57613155) (leaf 132503030833297))) (.fork (.fork (leaf 136904298930329) (leaf 4432411)) (.fork (leaf 120406926319643) (leaf 464449839883))))) :=
  ⟨⟨⟨(monoC true 29 10 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 129207986053219) (leaf 137997098901619)) (.fork (leaf 130303739076653) (leaf 4588027))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 70927023825015)) (.fork (leaf 4424133) (leaf 52212482138)))) (.fork (.fork (.fork (leaf 56630687948871) (leaf 118208171548823)) (.fork (leaf 95117218521101) (leaf 631))) (.fork (.fork (leaf 110511187435657) (leaf 437334549187)) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506031) (.fork (leaf 123709622509721) (leaf 128107132035209))) (.fork (.fork (leaf 69826572574823) (leaf 16516663028424859803)) (.fork (leaf 4260169) (leaf 4538777)))) (.fork (.fork (.fork (leaf 105015642808479) (leaf 124801482776611)) (.fork (leaf 1188499817268455153417153937504) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 4473335) (leaf 58399683)) (.fork (leaf 11545476112387) (leaf 140204578824383))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 70926621089897)) (.fork (leaf 132506789388457) (leaf 119307280507029))) (.fork (.fork (leaf 458543538941) (leaf 136901614297269)) (.fork (leaf 655) (leaf 53959077)))) (.fork (.fork (.fork (leaf 4211023) (leaf 4424181)) (.fork (leaf 473577759523) (leaf 583))) (.fork (.fork (leaf 101716972740661) (leaf 88521223397517)) (.fork (leaf 56908557) (leaf 4424129))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 48856629288) (leaf 133605897822307)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 4497955) (leaf 4424105)) (.fork (leaf 58384761) (leaf 4555177)))) (.fork (.fork (.fork (leaf 140204713140347) (leaf 4243835)) (.fork (leaf 4555201) (leaf 55530505150469))) (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 138003407855771) (leaf 121506572230797))))) :=
  ⟨⟨⟨⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 105015105871919) (leaf 4432411)) (.fork (leaf 1163737994057491022556762914902) (leaf 85214231748619))) (.fork (.fork (leaf 4506055) (leaf 16079778123998781467)) (.fork (leaf 458812007165) (leaf 101716973658265)))) (.fork (.fork (.fork (leaf 665) (leaf 4440461)) (.fork (leaf 141302345244833) (leaf 473846227747))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 66527500755017)) (.fork (leaf 52883652708) (leaf 455456154355))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 635) (.fork (leaf 123710025162959) (leaf 437603017411))) (.fork (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)) (.fork (leaf 57449295) (leaf 106114751783085)))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 80823433846787)) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))) (.fork (.fork (leaf 86322065793051) (leaf 56531679)) (.fork (leaf 4309265) (leaf 4424161))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54532587) (leaf 72019286728707)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 56631493189671) (leaf 55401045)) (.fork (leaf 4522421) (leaf 69825364418591)))) (.fork (.fork (.fork (leaf 615) (leaf 767577834835439090877182820374)) (.fork (leaf 4309361) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 132507192074449) (leaf 141304358772929)) (.fork (leaf 68726792233005) (leaf 16516627844052246619))))) :=
  ⟨⟨⟨⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424169) (.fork (leaf 1010224360840251973481320841240) (leaf 139100905971885))) (.fork (.fork (leaf 124801482793059) (leaf 5014110)) (.fork (leaf 54303183) (leaf 4407759)))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 58186665)) (.fork (leaf 141304358985975) (leaf 4325759))) (.fork (.fork (leaf 54494462076) (leaf 4407703)) (.fork (leaf 457066963705) (leaf 4456887))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 645) (leaf 1183547452611514839355532492894)) (.fork (leaf 53778831) (leaf 66528440279095))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)) (.fork (leaf 123705863938193) (leaf 57645927)))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 569)) (.fork (leaf 99509627953173) (leaf 4587977))) (.fork (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410)) (.fork (leaf 464718308107) (leaf 46732801122309))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 129208120270947) (.fork (leaf 114909770817677) (leaf 54876693))) (.fork (.fork (leaf 132505178546321) (leaf 137997233119347)) (.fork (leaf 1247920940039705215139034103928) (leaf 58384717)))) (.fork (.fork (.fork (leaf 140204578857083) (leaf 124808194449539)) (.fork (leaf 134705812644067) (leaf 98416693764227))) (.fork (.fork (leaf 55253571) (leaf 52822711)) (.fork (leaf 911196408632676376074215096368) (leaf 57088803))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 6 (by decide)),(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 105015105675311) (leaf 66526426865737)) (.fork (leaf 123710025179351) (leaf 16408510665058967587))) (.fork (.fork (leaf 1208304440598833875861399470184) (leaf 56171187)) (.fork (leaf 45501833335) (leaf 443509318355)))) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 58006419)) (.fork (leaf 4440573) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 639) (leaf 140202833862815)) (.fork (leaf 4530727) (leaf 106114751766673))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(monoC true 19 7 (by decide))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259)) (.fork (leaf 136904835801289) (leaf 16480616639220310139))) (.fork (.fork (leaf 4440557) (leaf 120407194820635)) (.fork (leaf 45631544647683) (leaf 46843117578)))) (.fork (.fork (.fork (leaf 4588001) (leaf 58384685)) (.fork (leaf 130304007577645) (leaf 4522491))) (.fork (.fork (leaf 96210556149799) (leaf 51944013910)) (.fork (leaf 454248047345) (leaf 629))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 87] (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4424157)) (.fork (leaf 67627683438675) (leaf 141304224555201))) (.fork (.fork (leaf 138004616012003) (leaf 4473241)) (.fork (leaf 461765157637) (leaf 140200686117039)))) (.fork (.fork (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960)) (.fork (leaf 985462536780692576485103419406) (leaf 445254361817))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 4407799)) (.fork (leaf 58383297) (leaf 105015105904687))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel)),(incC true 9 19 6 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66526426882133) (.fork (leaf 140204578889919) (leaf 85214231765019))) (.fork (.fork (leaf 15971660945005240323) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 101717107974313)))) (.fork (.fork (.fork (leaf 653) (leaf 111610833232003)) (.fork (leaf 53942691) (leaf 134705544077493))) (.fork (.fork (leaf 861672762837928402911926845468) (leaf 4596271)) (.fork (leaf 4571547) (leaf 56892171))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 42336097181701)) (.fork (leaf 129207851311203) (leaf 55056939))) (.fork (.fork (leaf 137996964552795) (leaf 4456953)) (.fork (leaf 1049843277800734667185996464168) (leaf 58384743)))) (.fork (.fork (.fork (leaf 139105067163771) (leaf 95115071070253)) (.fork (leaf 1153833264669796396540917596242) (leaf 4325755))) (.fork (.fork (leaf 4596271) (leaf 61029942616163)) (.fork (leaf 4571537) (leaf 452368769771))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(endC h 50 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 96218475782191) (leaf 85218258313243))) (.fork (.fork (leaf 132506789159081) (leaf 56138415)) (.fork (leaf 136901614280857) (leaf 671)))) (.fork (.fork (.fork (leaf 4505997) (leaf 54122937)) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (.fork (leaf 139105067180253) (leaf 4473301)) (.fork (leaf 455590388467) (leaf 5218380))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩,⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 6 (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 53582199)) (.fork (leaf 4456945) (leaf 470758843163))) (.fork (.fork (leaf 106114751766697) (leaf 89620063739907)) (.fork (leaf 16476099295160590435) (leaf 87421577486363)))) (.fork (.fork (.fork (leaf 463241732871) (leaf 125909315919971)) (.fork (leaf 4522465) (leaf 54680061))) (.fork (.fork (leaf 4301323) (leaf 4407803)) (.fork (leaf 4268551) (leaf 1119161876109595754168954421316))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4211047) (.fork (leaf 56630151028807) (leaf 4506085))) (.fork (.fork (leaf 55433817) (leaf 435857973953)) (.fork (leaf 822053845287149898848545570828) (leaf 122606218076311)))) (.fork (.fork (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)) (.fork (leaf 141304224751809) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 4506089) (leaf 56351433)) (.fork (leaf 113811198828687) (leaf 54335955))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 6 (by decide)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4506063) (leaf 476799378221)) (.fork (leaf 141304358985919) (leaf 70927023808625))) (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 136904835915977)) (.fork (leaf 55827081) (leaf 43488321625)))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 440690401997)) (.fork (leaf 136905641074869) (leaf 123705863905425))) (.fork (.fork (leaf 472369652513) (leaf 4522419)) (.fork (leaf 68725718491165) (leaf 38655893521))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1168690358751333830316596461656) (leaf 4538755)) (.fork (leaf 132507191861423) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 127008828055651) (leaf 990414902064898750246649135120)) (.fork (leaf 55024167) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 117110136316053) (leaf 452771472107))) (.fork (.fork (leaf 4424117) (leaf 4227441)) (.fork (leaf 467805692693) (leaf 141304358969537))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 4456919)) (.fork (leaf 62129722466349) (leaf 15935667331822084195))) (.fork (.fork (leaf 57730333745161) (leaf 1010224360840251973481186525208)) (.fork (leaf 460288582399) (leaf 681)))) (.fork (.fork (.fork (leaf 123709890961617) (leaf 96217938927759)) (.fork (leaf 124805778268291) (leaf 475322802985))) (.fork (.fork (leaf 4522493) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53746059) (.fork (leaf 69827109511255) (leaf 138005152948451))) (.fork (.fork (leaf 106113677893785) (leaf 40133315338245)) (.fork (leaf 4555265) (leaf 99513654485043)))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 4440451)) (.fork (leaf 4473289) (leaf 4588013))) (.fork (.fork (leaf 102814740209691) (leaf 56711925)) (.fork (leaf 47245819920) (leaf 133606032564323))))) :=
  ⟨⟨⟨(monoC true 6 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 137997098901611) (leaf 58384695)) (.fork (leaf 103915459813421) (leaf 141304224768245))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007)) (.fork (leaf 4440517) (leaf 66528037642343)))) (.fork (.fork (.fork (leaf 42414448713) (leaf 4522461)) (.fork (leaf 110512261177481) (leaf 53401953))) (.fork (.fork (leaf 66528306044981) (leaf 4243789)) (.fork (leaf 1228113899115955196763739390064) (leaf 141303956119745))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 4276553) (leaf 138004481728683))) (.fork (.fork (leaf 4571545) (leaf 56498907)) (.fork (leaf 4227345) (leaf 140200551833775)))) (.fork (.fork (.fork (leaf 124802288148579) (leaf 133)) (.fork (leaf 1188499817268455153417690808416) (leaf 54483429))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 4522487)) (.fork (leaf 478410187567) (leaf 37933755179011))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 131403384971311) (leaf 140204578693311)) (.fork (leaf 70926889590897) (leaf 4407751))) (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 57826173)))) (.fork (.fork (.fork (leaf 134702322065461) (leaf 121506840682651)) (.fork (leaf 466194883345) (leaf 4456897))) (.fork (.fork (leaf 4243813) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 451160662759))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,⟨(incC true 23 47 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105066262651) (.fork (leaf 4522489) (leaf 4456873))) (.fork (.fork (leaf 58384765) (leaf 64328208916533)) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 136904298930389)) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706)) (.fork (leaf 139104127590573) (leaf 102814874558491))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 61 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 463107498759) (leaf 4342033)) (.fork (leaf 4456929) (leaf 4505999))) (.fork (.fork (leaf 132506252353743) (leaf 4260217)) (.fork (leaf 58384657) (leaf 72020360470531)))) (.fork (.fork (.fork (leaf 65427317923927) (leaf 138004481400955)) (.fork (leaf 886434585716887172541300916262) (leaf 51272843340))) (.fork (.fork (leaf 4440549) (leaf 55417431)) (.fork (leaf 767577834835439091427274178582) (leaf 1178595087880760525202285363292))))) :=
  ⟨⟨⟨⟨(incC true 21 42 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53188935) (leaf 4334095)) (.fork (leaf 822053845287203942044074016780) (leaf 87421577519247))) (.fork (.fork (leaf 57252663) (leaf 141304224751857)) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606)) (.fork (leaf 125906229502117) (leaf 476665144109))))) :=
  ⟨⟨⟨⟨(monoC true 3 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 141304358985967) (leaf 96210421866511)) (.fork (leaf 54628696190) (leaf 55810695))) (.fork (.fork (leaf 4473271) (leaf 43354087511)) (.fork (leaf 440556167885) (leaf 29140078338053)))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 123708011454621)) (.fork (leaf 472235418401) (leaf 4440499))) (.fork (.fork (leaf 38521659407) (leaf 99513654517813)) (.fork (leaf 4505987) (leaf 4407707))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 132506252353681))) (.fork (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432)) (.fork (leaf 58384719) (leaf 4243797)))) (.fork (.fork (.fork (leaf 140204578791547) (leaf 124808731320451)) (.fork (leaf 50467438656) (leaf 128108474425541))) (.fork (.fork (leaf 116008879808643) (leaf 452637237995)) (.fork (leaf 134702322327605) (leaf 911196409186092210184164016176))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 38 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4538781) (leaf 467671458581)) (.fork (leaf 131404458745903) (leaf 141304358969585))) (.fork (.fork (leaf 136905775325399) (leaf 62129722662957)) (.fork (leaf 16404006515675783203) (leaf 1208304440340565946931072008296)))) (.fork (.fork (.fork (leaf 119307817394313) (leaf 460154348287)) (.fork (leaf 138001528610971) (leaf 679))) (.fork (.fork (leaf 34638307647519) (leaf 54155709)) (.fork (leaf 1143923699357457876775989264462) (leaf 4571565))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 122610110881991) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 53689057392) (leaf 455858856691)) (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (leaf 42951385169) (leaf 4555249)) (.fork (leaf 123708011454623) (leaf 132504104607917))) (.fork (.fork (leaf 123709622395033) (leaf 4407683)) (.fork (leaf 4424137) (leaf 16476112489837125755))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 102814740275227)) (.fork (leaf 56695539) (leaf 127008962797667))) (.fork (.fork (leaf 54712833) (leaf 137997233135739)) (.fork (leaf 1158785629216065251710269030484) (leaf 100615985504407)))) (.fork (.fork (.fork (leaf 42280214599) (leaf 4440541)) (.fork (leaf 92919001391241) (leaf 53385567))) (.fork (.fork (leaf 138004750229731) (leaf 4522393)) (.fork (leaf 140200686117023) (leaf 1188499817268455151218130681952))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 931005867666333557035696324664) (.fork (leaf 4456951) (leaf 478275953455))) (.fork (.fork (leaf 140204578824415) (leaf 132506789388489)) (.fork (leaf 55974555) (leaf 101717107974297)))) (.fork (.fork (.fork (leaf 43891023967) (leaf 95118293082253)) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787))) (.fork (.fork (leaf 39058595863) (leaf 4473305)) (.fork (leaf 708149458509379421723259224078) (leaf 4506059))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩,⟨⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 140203773255855) (leaf 88521223397525)) (.fork (leaf 466060649233) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 55531042054213)) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (leaf 451026428647) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 139105067032699) (leaf 124807791796355)) (.fork (leaf 50064736314) (leaf 4588003))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,⟨(incC true 23 47 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 13 26 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 55237185)) (.fork (leaf 139103322218709) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 4440477) (leaf 57072417)) (.fork (leaf 131403384938543) (leaf 4522495)))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 88520954912905)) (.fork (leaf 56154801) (leaf 45099130993))) (.fork (.fork (leaf 443375084243) (leaf 62127843434573)) (.fork (leaf 140204444672215) (leaf 57990033))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 4522453) (leaf 53286355050))) (.fork (.fork (leaf 55630449) (leaf 5218508)) (.fork (leaf 66524279136309) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 4489713) (leaf 123705863954585)) (.fork (leaf 97318390276241) (leaf 67626072694811))) (.fork (.fork (leaf 1267728283084220674327277469824) (leaf 107212249784323)) (.fork (leaf 4211019) (leaf 1218209169838954549289179250796))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 7 (by decide)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 87421577420827) (.fork (leaf 127008827564131) (leaf 46574649350))) (.fork (.fork (leaf 4538849) (leaf 103915728511021)) (.fork (leaf 4440571) (leaf 121510330671253)))) (.fork (.fork (.fork (leaf 454113813233) (leaf 42334217674757)) (.fork (leaf 767577834835439091427274276902) (leaf 1178586625400023222798062420060))) (.fork (.fork (leaf 67627817787491) (leaf 141303419347177)) (.fork (leaf 851768033450251791294591041560) (leaf 141304224686305))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 15 31 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 461630923525) (leaf 673482905652448238364382052364)) (.fork (leaf 445120127705) (leaf 1242968575382764907675556167798))) (.fork (.fork (leaf 127005338443943) (leaf 58219437)) (.fork (leaf 140204578889967) (leaf 136904835915945)))) (.fork (.fork (.fork (leaf 457335431929) (leaf 649)) (.fork (leaf 85221748859011) (leaf 139104664461493))) (.fork (.fork (leaf 123708011454617) (leaf 4571571)) (.fork (leaf 577) (leaf 4563499))))) :=
  ⟨⟨⟨⟨(incC true 20 41 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 17 35 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4522395)) (.fork (leaf 56875785) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 46734412161093) (leaf 133606435217507)) (.fork (leaf 990414902064898750246649167888) (leaf 55040553)))) (.fork (.fork (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)) (.fork (leaf 1049843277800703140339202981928) (leaf 138005018534011))) (.fork (.fork (leaf 68727732084829) (leaf 125908377215173)) (.fork (leaf 117110136348821) (leaf 4440501))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 141304358904033)) (.fork (leaf 62125695688749) (leaf 4473303))) (.fork (.fork (leaf 86322064891931) (leaf 128107668906183)) (.fork (leaf 1208304440598833875863278780520) (leaf 1010224360840251973481320742936)))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 4366867)) (.fork (leaf 46173003905) (leaf 69823216607263))) (.fork (.fork (leaf 443777786579) (leaf 124806046703747)) (.fork (leaf 58039191) (leaf 135804250415303))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528037642313) (.fork (leaf 119311441272983) (leaf 643))) (.fork (.fork (leaf 53762445) (leaf 69827109511223)) (.fork (leaf 138005287166179) (leaf 123705863938201)))) (.fork (.fork (.fork (leaf 57629541) (leaf 99509896421429)) (.fork (leaf 4465183) (leaf 4506057))) (.fork (.fork (leaf 120406926254107) (leaf 464584073995)) (.fork (leaf 47380054034) (leaf 125909316690019))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54843921) (leaf 132506252353737)) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 130304812884013) (leaf 141304224768237)) (.fork (leaf 1158785629363652716749034913876) (leaf 70927023824991)))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 633)) (.fork (leaf 110512261243017) (leaf 437468783299))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 4571567))))) :=
  ⟨⟨⟨⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4276569) (leaf 141303419248833)) (.fork (leaf 99517815234611) (leaf 62129856897071))) (.fork (.fork (leaf 16408563441617887363) (leaf 132507057823917)) (.fork (leaf 87421711769627) (leaf 56515293)))) (.fork (.fork (.fork (leaf 4260113) (leaf 1188490447982663666200514658400)) (.fork (leaf 54499815) (leaf 123709085573321))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 7129)) (.fork (leaf 1262776220732490710621275799678) (leaf 136904835899561))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(limitC h true)⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 458677773053) (leaf 106115288703129)) (.fork (leaf 980510172086854270676569718796) (leaf 53975463))) (.fork (.fork (leaf 473711993635) (leaf 4243805)) (.fork (leaf 138003542139035) (leaf 56924943)))) (.fork (.fork (.fork (leaf 4489665) (leaf 55531042086981)) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257))))) :=
  ⟨⟨⟨⟨(incC true 18 37 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4211067) (leaf 4522433)) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (.fork (leaf 4489617) (leaf 138003676356763)) (.fork (leaf 4325663) (leaf 59929625501773))) (.fork (.fork (leaf 121506572230805) (leaf 466329117457)) (.fork (leaf 131404458746023) (leaf 66526426882121))))) (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 1163737994057486516208356474966)) (.fork (leaf 85214231748627) (leaf 16084282273381965851))) (.fork (.fork (leaf 128108474212521) (leaf 56007327)) (.fork (leaf 136902151184565) (leaf 44562194537)))) (.fork (.fork (.fork (leaf 68723570810925) (leaf 56628540203047)) (.fork (leaf 57842559) (leaf 130303738880045))) (.fork (.fork (leaf 141304224768221) (leaf 123709890961621)) (.fork (leaf 70927023824959) (leaf 4506053)))))) (.fork (.fork (.fork (.fork (leaf 52615184480) (.fork (leaf 118209782161559) (leaf 55597677))) (.fork (.fork (leaf 42548682827) (leaf 1228109365533442170262822191216)) (.fork (leaf 97318524526761) (leaf 16404059292234702979)))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 86322065858587)) (.fork (leaf 462973264647) (leaf 140200551768223))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)) (.fork (leaf 931005867666333557036501762136) (leaf 4588023))))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 138005018271867)) (.fork (leaf 130303738617901) (leaf 121510599237829))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 4473269) (leaf 52232641437727)))) (.fork (.fork (.fork (leaf 41206341687) (leaf 434381398715)) (.fork (leaf 4292977) (leaf 105014166282395))) (.fork (.fork (leaf 141304358904001) (leaf 87421576536091)) (.fork (leaf 59930162339885) (leaf 141303956250857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (.fork (leaf 103915996946589) (leaf 689))) (.fork (.fork (leaf 123709890961569) (leaf 113811198713999)) (.fork (leaf 124806583574659) (leaf 475457037097)))) (.fork (.fork (.fork (leaf 4588029) (leaf 54225993848)) (.fork (leaf 135804115935383) (leaf 55794309))) (.fork (.fork (leaf 43433863667727) (leaf 4407735)) (.fork (leaf 43219853397) (leaf 1183547452574598831010953281630))))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 66528440279127)) (.fork (leaf 138005018599635) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 38118957065) (leaf 4473219)) (.fork (leaf 4538825) (leaf 120409073868827)))) (.fork (.fork (.fork (leaf 56728311) (leaf 125909316427875)) (.fork (leaf 54860307) (leaf 123709085524113))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 58384713)) (.fork (leaf 139105066770555) (leaf 4407763)))))) (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 130307766132963)) (.fork (leaf 85222285795459) (leaf 452503003883))) (.fork (.fork (leaf 123709890928797) (leaf 911196409186092210184163819568)) (.fork (leaf 467537224469) (leaf 1163737994057491022557568614486)))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 460020114175)) (.fork (leaf 673) (leaf 4571533))) (.fork (.fork (leaf 54139323) (leaf 1143928535577249675705230409806)) (.fork (leaf 44535523155985) (leaf 140204444672183))))) (.fork (.fork (.fork (.fork (leaf 89618989211651) (leaf 4506029)) (.fork (leaf 4424189) (leaf 62129454227529))) (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579)) (.fork (leaf 25840603766799) (leaf 42817151055)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 53598585)) (.fork (leaf 4506097) (leaf 470893077275))) (.fork (.fork (leaf 132503030833321) (leaf 67626072629275)) (.fork (leaf 99509627953203) (leaf 136903762026649)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 107213323526147) (.fork (leaf 4243787) (leaf 4424173))) (.fork (.fork (leaf 102815008776219) (leaf 141304358510783)) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (.fork (leaf 4489723) (leaf 51809779796)) (.fork (leaf 56630687899719) (leaf 55450203))) (.fork (.fork (leaf 42145980485) (leaf 435992208065)) (.fork (leaf 132507057856721) (leaf 122606218076303))))) (.fork (.fork (.fork (.fork (leaf 57285435) (leaf 4407727)) (.fork (leaf 851768032564776548909739212824) (leaf 141304224686273))) (.fork (.fork (leaf 62125695672337) (leaf 4456857)) (.fork (leaf 56367819) (leaf 106115691307167)))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 54352341)) (.fork (leaf 4587983) (leaf 62127843418129))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333)) (.fork (leaf 140204578889951) (leaf 15976165094388424707)))))) (.fork (.fork (.fork (.fork (leaf 4571543) (.fork (leaf 106115288719541) (leaf 43756789853))) (.fork (.fork (leaf 4407775) (leaf 94018647187587)) (.fork (leaf 53926305) (leaf 139104664330421)))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 4571523)) (.fork (leaf 4538779) (leaf 48453926946))) (.fork (.fork (leaf 55530505183301) (leaf 129207851573347)) (.fork (leaf 450892194535) (leaf 58384741))))) (.fork (.fork (.fork (.fork (leaf 4571561) (leaf 139105067229307)) (.fork (leaf 1153833264669805403740172337234) (leaf 47832447049751))) (.fork (.fork (leaf 4571585) (leaf 49796268086)) (.fork (leaf 4506083) (leaf 4538769)))) (.fork (.fork (.fork (leaf 55220799) (leaf 134702591025205)) (.fork (leaf 138003407790235) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 136905372803241)) (.fork (leaf 136901614280873) (leaf 44964896879))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 4424109) (leaf 96210421899303))) (.fork (.fork (leaf 4440533) (leaf 4587973)) (.fork (leaf 55614063) (leaf 140202833862871)))) (.fork (.fork (.fork (leaf 53565813) (leaf 4424177)) (.fork (leaf 57465681) (leaf 132503030849709))) (.fork (.fork (leaf 67626206978075) (leaf 123709622493337)) (.fork (leaf 107211712913411) (leaf 1129066605497276867736515969096))))) (.fork (.fork (.fork (.fork (leaf 16480603444543774819) (leaf 817101480593356629586108497930)) (.fork (leaf 120407060602907) (leaf 56548065))) (.fork (.fork (leaf 54663675) (leaf 123709085573265)) (.fork (leaf 4276601) (leaf 1252872095844639916863203786938)))) (.fork (.fork (.fork (leaf 4243837) (leaf 1119166711812874212685653246020)) (.fork (leaf 51407077454) (leaf 47834058006599))) (.fork (.fork (leaf 453979579121) (leaf 42334217707533)) (.fork (leaf 53205321) (leaf 4358513)))))) (.fork (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 141304224751841)) (.fork (leaf 4473321) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 106115691372719) (leaf 42686259806)) (.fork (leaf 444985893593) (leaf 44535388905489)))) (.fork (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 100617059377319)) (.fork (leaf 58203051) (leaf 1124119076801860423673539772486))) (.fork (.fork (leaf 132506789404841) (leaf 4473239)) (.fork (leaf 457201197817) (leaf 4522423))))) (.fork (.fork (.fork (.fork (leaf 647) (leaf 55528894341157)) (.fork (leaf 827006209980988204657079271438) (leaf 136905641205941))) (.fork (.fork (leaf 106113677861009) (leaf 57662313)) (.fork (leaf 575) (leaf 4530727)))) (.fork (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 140203907735727)) (.fork (leaf 4440475) (leaf 464852542219))) (.fork (.fork (leaf 99515801968661) (leaf 48051224604)) (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997233119323) (.fork (leaf 4243795) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 58384725)) (.fork (leaf 140204578660475) (leaf 4522451)))) (.fork (.fork (.fork (leaf 70926889607261) (leaf 50601672770)) (.fork (leaf 51132995575877) (leaf 134706081079523))) (.fork (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100)) (.fork (leaf 4972718) (leaf 139103322218653))))) (.fork (.fork (.fork (.fork (leaf 53008689) (leaf 911196409186092210184164016208)) (.fork (leaf 57105189) (leaf 131403384741935))) (.fork (.fork (leaf 141304358969569) (leaf 4407767)) (.fork (leaf 68727060930605) (leaf 15940171481205268579)))) (.fork (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 56187573)) (.fork (leaf 138001260109979) (leaf 45636067449))) (.fork (.fork (leaf 69823216672815) (leaf 443643552467)) (.fork (leaf 1143928535577249675705230868558) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 4489725))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 128106594902153) (leaf 69827109511271)))) (.fork (.fork (.fork (leaf 4588017) (leaf 88521223381137)) (.fork (leaf 57613155) (leaf 132503030833297))) (.fork (.fork (leaf 136904298930329) (leaf 4432411)) (.fork (leaf 120406926319643) (leaf 464449839883))))) (.fork (.fork (.fork (.fork (leaf 129207986053219) (leaf 137997098901619)) (.fork (leaf 130303739076653) (leaf 4588027))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 70927023825015)) (.fork (leaf 4424133) (leaf 52212482138)))) (.fork (.fork (.fork (leaf 56630687948871) (leaf 118208171548823)) (.fork (leaf 95117218521101) (leaf 631))) (.fork (.fork (leaf 110511187435657) (leaf 437334549187)) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506031) (.fork (leaf 123709622509721) (leaf 128107132035209))) (.fork (.fork (leaf 69826572574823) (leaf 16516663028424859803)) (.fork (leaf 4260169) (leaf 4538777)))) (.fork (.fork (.fork (leaf 105015642808479) (leaf 124801482776611)) (.fork (leaf 1188499817268455153417153937504) (leaf 931005867408065628105368862776))) (.fork (.fork (leaf 4473335) (leaf 58399683)) (.fork (leaf 11545476112387) (leaf 140204578824383))))) (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 70926621089897)) (.fork (leaf 132506789388457) (leaf 119307280507029))) (.fork (.fork (leaf 458543538941) (leaf 136901614297269)) (.fork (leaf 655) (leaf 53959077)))) (.fork (.fork (.fork (leaf 4211023) (leaf 4424181)) (.fork (leaf 473577759523) (leaf 583))) (.fork (.fork (leaf 101716972740661) (leaf 88521223397517)) (.fork (leaf 56908557) (leaf 4424129)))))) (.fork (.fork (.fork (.fork (.fork (leaf 48856629288) (leaf 133605897822307)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 4497955) (leaf 4424105)) (.fork (leaf 58384761) (leaf 4555177)))) (.fork (.fork (.fork (leaf 140204713140347) (leaf 4243835)) (.fork (leaf 4555201) (leaf 55530505150469))) (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 138003407855771) (leaf 121506572230797))))) (.fork (.fork (.fork (.fork (leaf 105015105871919) (leaf 4432411)) (.fork (leaf 1163737994057491022556762914902) (leaf 85214231748619))) (.fork (.fork (leaf 4506055) (leaf 16079778123998781467)) (.fork (leaf 458812007165) (leaf 101716973658265)))) (.fork (.fork (.fork (leaf 665) (leaf 4440461)) (.fork (leaf 141302345244833) (leaf 473846227747))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 66527500755017)) (.fork (leaf 52883652708) (leaf 455456154355)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 635) (.fork (leaf 123710025162959) (leaf 437603017411))) (.fork (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)) (.fork (leaf 57449295) (leaf 106114751783085)))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 80823433846787)) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))) (.fork (.fork (leaf 86322065793051) (leaf 56531679)) (.fork (leaf 4309265) (leaf 4424161))))) (.fork (.fork (.fork (.fork (leaf 54532587) (leaf 72019286728707)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 56631493189671) (leaf 55401045)) (.fork (leaf 4522421) (leaf 69825364418591)))) (.fork (.fork (.fork (leaf 615) (leaf 767577834835439090877182820374)) (.fork (leaf 4309361) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 132507192074449) (leaf 141304358772929)) (.fork (leaf 68726792233005) (leaf 16516627844052246619)))))) (.fork (.fork (.fork (.fork (leaf 4424169) (.fork (leaf 1010224360840251973481320841240) (leaf 139100905971885))) (.fork (.fork (leaf 124801482793059) (leaf 5014110)) (.fork (leaf 54303183) (leaf 4407759)))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 58186665)) (.fork (leaf 141304358985975) (leaf 4325759))) (.fork (.fork (leaf 54494462076) (leaf 4407703)) (.fork (leaf 457066963705) (leaf 4456887))))) (.fork (.fork (.fork (.fork (leaf 645) (leaf 1183547452611514839355532492894)) (.fork (leaf 53778831) (leaf 66528440279095))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)) (.fork (leaf 123705863938193) (leaf 57645927)))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 569)) (.fork (leaf 99509627953173) (leaf 4587977))) (.fork (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410)) (.fork (leaf 464718308107) (leaf 46732801122309))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129208120270947) (.fork (leaf 114909770817677) (leaf 54876693))) (.fork (.fork (leaf 132505178546321) (leaf 137997233119347)) (.fork (leaf 1247920940039705215139034103928) (leaf 58384717)))) (.fork (.fork (.fork (leaf 140204578857083) (leaf 124808194449539)) (.fork (leaf 134705812644067) (leaf 98416693764227))) (.fork (.fork (leaf 55253571) (leaf 52822711)) (.fork (leaf 911196408632676376074215096368) (leaf 57088803))))) (.fork (.fork (.fork (.fork (leaf 105015105675311) (leaf 66526426865737)) (.fork (leaf 123710025179351) (leaf 16408510665058967587))) (.fork (.fork (leaf 1208304440598833875861399470184) (leaf 56171187)) (.fork (leaf 45501833335) (leaf 443509318355)))) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 58006419)) (.fork (leaf 4440573) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 639) (leaf 140202833862815)) (.fork (leaf 4530727) (leaf 106114751766673)))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259)) (.fork (leaf 136904835801289) (leaf 16480616639220310139))) (.fork (.fork (leaf 4440557) (leaf 120407194820635)) (.fork (leaf 45631544647683) (leaf 46843117578)))) (.fork (.fork (.fork (leaf 4588001) (leaf 58384685)) (.fork (leaf 130304007577645) (leaf 4522491))) (.fork (.fork (leaf 96210556149799) (leaf 51944013910)) (.fork (leaf 454248047345) (leaf 629))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4424157)) (.fork (leaf 67627683438675) (leaf 141304224555201))) (.fork (.fork (leaf 138004616012003) (leaf 4473241)) (.fork (leaf 461765157637) (leaf 140200686117039)))) (.fork (.fork (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960)) (.fork (leaf 985462536780692576485103419406) (leaf 445254361817))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 4407799)) (.fork (leaf 58383297) (leaf 105015105904687)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882133) (.fork (leaf 140204578889919) (leaf 85214231765019))) (.fork (.fork (leaf 15971660945005240323) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 101717107974313)))) (.fork (.fork (.fork (leaf 653) (leaf 111610833232003)) (.fork (leaf 53942691) (leaf 134705544077493))) (.fork (.fork (leaf 861672762837928402911926845468) (leaf 4596271)) (.fork (leaf 4571547) (leaf 56892171))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 42336097181701)) (.fork (leaf 129207851311203) (leaf 55056939))) (.fork (.fork (leaf 137996964552795) (leaf 4456953)) (.fork (leaf 1049843277800734667185996464168) (leaf 58384743)))) (.fork (.fork (.fork (leaf 139105067163771) (leaf 95115071070253)) (.fork (leaf 1153833264669796396540917596242) (leaf 4325755))) (.fork (.fork (leaf 4596271) (leaf 61029942616163)) (.fork (leaf 4571537) (leaf 452368769771)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 96218475782191) (leaf 85218258313243))) (.fork (.fork (leaf 132506789159081) (leaf 56138415)) (.fork (leaf 136901614280857) (leaf 671)))) (.fork (.fork (.fork (leaf 4505997) (leaf 54122937)) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (.fork (leaf 139105067180253) (leaf 4473301)) (.fork (leaf 455590388467) (leaf 5218380))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 53582199)) (.fork (leaf 4456945) (leaf 470758843163))) (.fork (.fork (leaf 106114751766697) (leaf 89620063739907)) (.fork (leaf 16476099295160590435) (leaf 87421577486363)))) (.fork (.fork (.fork (leaf 463241732871) (leaf 125909315919971)) (.fork (leaf 4522465) (leaf 54680061))) (.fork (.fork (leaf 4301323) (leaf 4407803)) (.fork (leaf 4268551) (leaf 1119161876109595754168954421316))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (.fork (leaf 56630151028807) (leaf 4506085))) (.fork (.fork (leaf 55433817) (leaf 435857973953)) (.fork (leaf 822053845287149898848545570828) (leaf 122606218076311)))) (.fork (.fork (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)) (.fork (leaf 141304224751809) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 4506089) (leaf 56351433)) (.fork (leaf 113811198828687) (leaf 54335955))))) (.fork (.fork (.fork (.fork (leaf 4506063) (leaf 476799378221)) (.fork (leaf 141304358985919) (leaf 70927023808625))) (.fork (.fork (leaf 1124119076506712518494186946630) (leaf 136904835915977)) (.fork (leaf 55827081) (leaf 43488321625)))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 440690401997)) (.fork (leaf 136905641074869) (leaf 123705863905425))) (.fork (.fork (leaf 472369652513) (leaf 4522419)) (.fork (leaf 68725718491165) (leaf 38655893521)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1168690358751333830316596461656) (leaf 4538755)) (.fork (leaf 132507191861423) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 127008828055651) (leaf 990414902064898750246649135120)) (.fork (leaf 55024167) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)) (.fork (leaf 117110136316053) (leaf 452771472107))) (.fork (.fork (leaf 4424117) (leaf 4227441)) (.fork (leaf 467805692693) (leaf 141304358969537))))) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 4456919)) (.fork (leaf 62129722466349) (leaf 15935667331822084195))) (.fork (.fork (leaf 57730333745161) (leaf 1010224360840251973481186525208)) (.fork (leaf 460288582399) (leaf 681)))) (.fork (.fork (.fork (leaf 123709890961617) (leaf 96217938927759)) (.fork (leaf 124805778268291) (leaf 475322802985))) (.fork (.fork (leaf 4522493) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53746059) (.fork (leaf 69827109511255) (leaf 138005152948451))) (.fork (.fork (leaf 106113677893785) (leaf 40133315338245)) (.fork (leaf 4555265) (leaf 99513654485043)))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 4440451)) (.fork (leaf 4473289) (leaf 4588013))) (.fork (.fork (leaf 102814740209691) (leaf 56711925)) (.fork (leaf 47245819920) (leaf 133606032564323))))) (.fork (.fork (.fork (.fork (leaf 137997098901611) (leaf 58384695)) (.fork (leaf 103915459813421) (leaf 141304224768245))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007)) (.fork (leaf 4440517) (leaf 66528037642343)))) (.fork (.fork (.fork (leaf 42414448713) (leaf 4522461)) (.fork (leaf 110512261177481) (leaf 53401953))) (.fork (.fork (leaf 66528306044981) (leaf 4243789)) (.fork (leaf 1228113899115955196763739390064) (leaf 141303956119745)))))) (.fork (.fork (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 4276553) (leaf 138004481728683))) (.fork (.fork (leaf 4571545) (leaf 56498907)) (.fork (leaf 4227345) (leaf 140200551833775)))) (.fork (.fork (.fork (leaf 124802288148579) (leaf 133)) (.fork (leaf 1188499817268455153417690808416) (leaf 54483429))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 4522487)) (.fork (leaf 478410187567) (leaf 37933755179011))))) (.fork (.fork (.fork (.fork (leaf 131403384971311) (leaf 140204578693311)) (.fork (leaf 70926889590897) (leaf 4407751))) (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 57826173)))) (.fork (.fork (.fork (leaf 134702322065461) (leaf 121506840682651)) (.fork (leaf 466194883345) (leaf 4456897))) (.fork (.fork (leaf 4243813) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 451160662759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105066262651) (.fork (leaf 4522489) (leaf 4456873))) (.fork (.fork (leaf 58384765) (leaf 64328208916533)) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 136904298930389)) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706)) (.fork (leaf 139104127590573) (leaf 102814874558491))))) (.fork (.fork (.fork (.fork (leaf 463107498759) (leaf 4342033)) (.fork (leaf 4456929) (leaf 4505999))) (.fork (.fork (leaf 132506252353743) (leaf 4260217)) (.fork (leaf 58384657) (leaf 72020360470531)))) (.fork (.fork (.fork (leaf 65427317923927) (leaf 138004481400955)) (.fork (leaf 886434585716887172541300916262) (leaf 51272843340))) (.fork (.fork (leaf 4440549) (leaf 55417431)) (.fork (leaf 767577834835439091427274178582) (leaf 1178595087880760525202285363292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 53188935) (leaf 4334095)) (.fork (leaf 822053845287203942044074016780) (leaf 87421577519247))) (.fork (.fork (leaf 57252663) (leaf 141304224751857)) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606)) (.fork (leaf 125906229502117) (leaf 476665144109))))) (.fork (.fork (.fork (.fork (leaf 141304358985967) (leaf 96210421866511)) (.fork (leaf 54628696190) (leaf 55810695))) (.fork (.fork (leaf 4473271) (leaf 43354087511)) (.fork (leaf 440556167885) (leaf 29140078338053)))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 123708011454621)) (.fork (leaf 472235418401) (leaf 4440499))) (.fork (.fork (leaf 38521659407) (leaf 99513654517813)) (.fork (leaf 4505987) (leaf 4407707))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 132506252353681))) (.fork (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432)) (.fork (leaf 58384719) (leaf 4243797)))) (.fork (.fork (.fork (leaf 140204578791547) (leaf 124808731320451)) (.fork (leaf 50467438656) (leaf 128108474425541))) (.fork (.fork (leaf 116008879808643) (leaf 452637237995)) (.fork (leaf 134702322327605) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (leaf 4538781) (leaf 467671458581)) (.fork (leaf 131404458745903) (leaf 141304358969585))) (.fork (.fork (leaf 136905775325399) (leaf 62129722662957)) (.fork (leaf 16404006515675783203) (leaf 1208304440340565946931072008296)))) (.fork (.fork (.fork (leaf 119307817394313) (leaf 460154348287)) (.fork (leaf 138001528610971) (leaf 679))) (.fork (.fork (leaf 34638307647519) (leaf 54155709)) (.fork (leaf 1143923699357457876775989264462) (leaf 4571565)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 122610110881991) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 53689057392) (leaf 455858856691)) (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (leaf 42951385169) (leaf 4555249)) (.fork (leaf 123708011454623) (leaf 132504104607917))) (.fork (.fork (leaf 123709622395033) (leaf 4407683)) (.fork (leaf 4424137) (leaf 16476112489837125755))))) (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 102814740275227)) (.fork (leaf 56695539) (leaf 127008962797667))) (.fork (.fork (leaf 54712833) (leaf 137997233135739)) (.fork (leaf 1158785629216065251710269030484) (leaf 100615985504407)))) (.fork (.fork (.fork (leaf 42280214599) (leaf 4440541)) (.fork (leaf 92919001391241) (leaf 53385567))) (.fork (.fork (leaf 138004750229731) (leaf 4522393)) (.fork (leaf 140200686117023) (leaf 1188499817268455151218130681952))))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557035696324664) (.fork (leaf 4456951) (leaf 478275953455))) (.fork (.fork (leaf 140204578824415) (leaf 132506789388489)) (.fork (leaf 55974555) (leaf 101717107974297)))) (.fork (.fork (.fork (leaf 43891023967) (leaf 95118293082253)) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787))) (.fork (.fork (leaf 39058595863) (leaf 4473305)) (.fork (leaf 708149458509379421723259224078) (leaf 4506059))))) (.fork (.fork (.fork (.fork (leaf 140203773255855) (leaf 88521223397525)) (.fork (leaf 466060649233) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 55531042054213)) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (leaf 451026428647) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 139105067032699) (leaf 124807791796355)) (.fork (leaf 50064736314) (leaf 4588003)))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 55237185)) (.fork (leaf 139103322218709) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 4440477) (leaf 57072417)) (.fork (leaf 131403384938543) (leaf 4522495)))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 88520954912905)) (.fork (leaf 56154801) (leaf 45099130993))) (.fork (.fork (leaf 443375084243) (leaf 62127843434573)) (.fork (leaf 140204444672215) (leaf 57990033))))) (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 4522453) (leaf 53286355050))) (.fork (.fork (leaf 55630449) (leaf 5218508)) (.fork (leaf 66524279136309) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 4489713) (leaf 123705863954585)) (.fork (leaf 97318390276241) (leaf 67626072694811))) (.fork (.fork (leaf 1267728283084220674327277469824) (leaf 107212249784323)) (.fork (leaf 4211019) (leaf 1218209169838954549289179250796)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421577420827) (.fork (leaf 127008827564131) (leaf 46574649350))) (.fork (.fork (leaf 4538849) (leaf 103915728511021)) (.fork (leaf 4440571) (leaf 121510330671253)))) (.fork (.fork (.fork (leaf 454113813233) (leaf 42334217674757)) (.fork (leaf 767577834835439091427274276902) (leaf 1178586625400023222798062420060))) (.fork (.fork (leaf 67627817787491) (leaf 141303419347177)) (.fork (leaf 851768033450251791294591041560) (leaf 141304224686305))))) (.fork (.fork (.fork (.fork (leaf 461630923525) (leaf 673482905652448238364382052364)) (.fork (leaf 445120127705) (leaf 1242968575382764907675556167798))) (.fork (.fork (leaf 127005338443943) (leaf 58219437)) (.fork (leaf 140204578889967) (leaf 136904835915945)))) (.fork (.fork (.fork (leaf 457335431929) (leaf 649)) (.fork (leaf 85221748859011) (leaf 139104664461493))) (.fork (.fork (leaf 123708011454617) (leaf 4571571)) (.fork (leaf 577) (leaf 4563499)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4522395)) (.fork (leaf 56875785) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 46734412161093) (leaf 133606435217507)) (.fork (leaf 990414902064898750246649167888) (leaf 55040553)))) (.fork (.fork (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)) (.fork (leaf 1049843277800703140339202981928) (leaf 138005018534011))) (.fork (.fork (leaf 68727732084829) (leaf 125908377215173)) (.fork (leaf 117110136348821) (leaf 4440501))))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 141304358904033)) (.fork (leaf 62125695688749) (leaf 4473303))) (.fork (.fork (leaf 86322064891931) (leaf 128107668906183)) (.fork (leaf 1208304440598833875863278780520) (leaf 1010224360840251973481320742936)))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 4366867)) (.fork (leaf 46173003905) (leaf 69823216607263))) (.fork (.fork (leaf 443777786579) (leaf 124806046703747)) (.fork (leaf 58039191) (leaf 135804250415303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528037642313) (.fork (leaf 119311441272983) (leaf 643))) (.fork (.fork (leaf 53762445) (leaf 69827109511223)) (.fork (leaf 138005287166179) (leaf 123705863938201)))) (.fork (.fork (.fork (leaf 57629541) (leaf 99509896421429)) (.fork (leaf 4465183) (leaf 4506057))) (.fork (.fork (leaf 120406926254107) (leaf 464584073995)) (.fork (leaf 47380054034) (leaf 125909316690019))))) (.fork (.fork (.fork (.fork (leaf 54843921) (leaf 132506252353737)) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 130304812884013) (leaf 141304224768237)) (.fork (leaf 1158785629363652716749034913876) (leaf 70927023824991)))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 633)) (.fork (leaf 110512261243017) (leaf 437468783299))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 4571567)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276569) (leaf 141303419248833)) (.fork (leaf 99517815234611) (leaf 62129856897071))) (.fork (.fork (leaf 16408563441617887363) (leaf 132507057823917)) (.fork (leaf 87421711769627) (leaf 56515293)))) (.fork (.fork (.fork (leaf 4260113) (leaf 1188490447982663666200514658400)) (.fork (leaf 54499815) (leaf 123709085573321))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 7129)) (.fork (leaf 1262776220732490710621275799678) (leaf 136904835899561))))) (.fork (.fork (.fork (.fork (leaf 458677773053) (leaf 106115288703129)) (.fork (leaf 980510172086854270676569718796) (leaf 53975463))) (.fork (.fork (leaf 473711993635) (leaf 4243805)) (.fork (leaf 138003542139035) (leaf 56924943)))) (.fork (.fork (.fork (leaf 4489665) (leaf 55531042086981)) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281878,120139825651606370488344,8151543455005983469279744050,35850991769168171140677920210108709190340688,64095750325580225478420028559449,3961659608259595000986059673691,64313627772494452406802274422876,14383355602767965,127596536630518583396,116292382422731106390117,8451416384296620163979120744,8451416384296690532723298410,559878120757257931113495510918467722,35851022341412074193742996997671095638266000,147384471707,78929162243978103665840319288393709218534827495584,122368679916897112232,8151540208379026496398659753,3822993396831870252159535780010,4476666847251496850742610890924,4476647504438383016675815592109,36775956654,38386765999,38923702448,40534511793,49125494962,52884050099,53420986548,53957922997,54494859446,55568732343,56105668792,56642605241,57179541690,57716478139,58253414588,59327287485,59864223934,62548906175,64159715520,64696651969,66307461314,66844397763,68992143556,170744811717,64987767121915256146639552876742,1901354979528,1907260625097,127989809984170758347,15624128417435862,15575371702440151,1038482444534174224814298,8451416384314775299976958198,303476245283290184458277115,64095780548725715844149396214012,2414432684983263628590909325426887180690417430663435,1761687081228,120541450510,120540664080,122688147730,146312696083,150605435156,148996395285,145238757654,93546141322454630607524528180994954336668687929626,147384996123,149531693340,64095819234351943512282986811677,54766539039,329669071140211767414142190870798504227,129132171557,133426352422,114098213159,35846829956313368569079858390202971431473450,118260847290719539500,121467608145554379058,117432083801528930624,1344012992422486294958008871585589908982561201649193292,244597424051107799771622916636940865870,252573684006177816238196290913606439247,300707184746433506198922790395136668961347834207,8153984033592630577723019618,4482700129461215894136961126892461298020,106551312390378294972773,148461097318,150606221671,1840079802728,959924146214113622600290666,4390452646498761488208513670750729769323,4448938678313297786616281181403064930671,4463560186266931861218223059066148721008,3644632100508856551023087980913,43812342201985809133755960339599730,15324652449206646,1797660381561,1803565961594,15320253865824635,1031704150026294503215490,145237709190,1798198038920,1798735696270,311057201673539447808240220712296157584,150605697425,148997968274,126769088193474859412,1846523040150,1852427899288,121503641340619854233,1834710438298,15478992077164960,1028742545615871454319011,1025495918658898573234596,1022249291701925692150181,15223485031092648,25151980588367353846827924534792617,14682453367886251,14682447462109614,145239019951,281811021314183953288591506789509632432,337644682622688423273093138116352283057,121467801659600867762,15474204284391859,15421421283807668,148459786682,123125328636371276219,15131114779873724,69235813989854400959545846600126,126764729727234609599,38682501290526603175637321275183071092642245,4721985020816235739213540194724495856073,32129357318943664109058115315831242,147386503627,3268289863133344097525284803020,70581075010332554258768285503952,1051739546661867618931156,567179788214572678761046820105851356,147386044893,4615343940339763719919879950814,122688934368,225985959985051634747715398348646781410,1051739511868956834992612,15025548778312165,15175076990783974,576414167304315092601760240004043248,127197027064102097393,8536047980341835442569941491,129132630517,8262800935296587160455746039,148458738168,147386438137,69927305056287634861903425376763,14928779943711228,122296565148254540285,135573836287]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 51458802762756014494561948346249788824671849618214368839389211792475720351613497154431953818834353826134887563541823692522199383762978266515883662607979043250946046993706578242908984153134294239140423858703595109122219163669679577054353007883542846998128377464126307786343014942536660259357510602113612866715718491189873571131983097881456429301066702044570743742235829475419953834030469664238163589754992171400414418658407154040993112367747957597466186073515751061525878423485333905893890675825024581867494245916310022130347632097950457654472901075400510217754179675623744259346357965388412369118596928811240303883872069278095587151346460316552620182562365463041559497155788718904631869886775673977746892675749214993763544941881098845878036218729717329421074230811129278518382947362623489373907624630443011267848143636563295247664548821093068610154443262635863631388716564153217564787382040700498827722226613935419018335247441700360604796906787755373183489737513965685396240677602392762143111322281618508650986372115339132771257025217065823905809609925951086633305151149750374861856120320517018859979331783811317692834157824830483377077899158801558465237022630785791155088268878835092357190042386105580870243921912416624278879046376208544145368072078294746430429719723728825043949269444179750949716118916070144667041740824111364497021862225252830770648897867427458005143160916588861259869647272495133970544089984095377603541778845720368987806154972992122977410438801471082468976090982370929613835113783950900612962954482549847006340917274248766630724076799538050237700080076021273735133722855804139430291720781111579643270439025797603881990451654813525620263067016379881344154942821334155151967145593353867188044637924126121787733283896651718171606665626824435395170723496625659150976940485402464070939160666028850989217306386069818690913598597961832249414093413065633951758706844414191736082301618585376077282360496151021550514320310877867830608449883825284016532404459359417979108247808387913182557474887542213719577077330412873777596088554400826484885973799689924542764555557782368837721087587158496145436900936018159673271667086409579941419945113045775553899089054525435123236160015735648681329128417470677246248585976598294481556476157092863128684303294284874147083609153654016337452553462689107881920921676726791586478816239936279591684812001078751209326758569056140357645369274696741339323880955480204074309782709353271265362601134639797092333679291800372507450394293593741273407504238060909185739161953282928794913317124704584210846234317408462566046977246765518704657782368913830144868553232995214880614387611024578507706852062233501412962118988837368244315978136826277120343602665559871524888011226810725956962796319915763454411071436897218740145843801488876729531435817487288752484131550017541439857305654404240705110369806520635770129457916240888082005828591947458511681541883660573616361573385146664083335387043136770453322275871897662731052415621524216421975805987861059595709136331262547221856563632984271619136461633317850919834629184849500750952902505545874100423980647453045510977187920745086174148880996366414156444933586085132495476825233333109204511049453743004022627588532682489820725865972806087315155541027870501682246680112184083260612732466386935171187882553558888947155183222541728290113567162743132987340759688412119866524822774040518907295429944040082703703214890)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [127161046494980149771,1051739115552189626389004,8398524109233535368553402893,8345329897430965788102201870,36097637999154036990390459032986088808485391,126372767029025149456,8371927150906203168004215313,36696546927986850750328854476329543383749139,27585295333006009325259093646643732,38682441475266792854423040603865357403099678,128386126751916298801,8451413137669663191098036788,38944454999495923014058473184825913,1041729071504341245628988,121503834854666342974,126764681347112178242,123918058929422537284,4971874301383395579727426818629,124314230557874655814,8451413137669733559842214472,244591987909763624186192053007472300617,121936281575574475338,150607008331,3367337155829698736964179202636,68800059097207241285037682954830,303082807363423605350829432214898610776,69235813985132034476676201386587,1870148244063,41945271053836209382297112546185825,285804709538530755002259443106017907298,15122317612913251,2341312181351504846707599446925935919960680,3268289863133308068728265839209,70581075010332608579074835452525,225985960004830868458990729612585734766,15623750214062705,145237971577,14981562944295546,35536663516926800410117125085893243,120674974606304744061,8098360459508637163815441022,69235813991036703948119510979203,4736615763168766612058005986942802563718,133427139208,93181479624075225660707078188822138465730928054926,721432659414742996290029622703245380099675493947675282,69235815202176403069772645077654,4498792517521652513444419076240152007332,147387617957,297765327136073585753056527721607205544,1640342680438055076663058560496212151691036821623902894,14590089022247599,43893531317140859200334999466349233,303082401606292808860307489078749958835,297767761025218769955777777254577214134,15623756119839415,121900248380509000376,4446932103659464068746516370106,82949852973047826185738552011429001487106198213308,76006292801014731719675900597689718104484476097215,76006292801014731719675900597247140372899712733890,334986226591506927531424716490396046020,46710264517,281811021314183953288591506791925551814,148457951949,14827588903342808,1045270882404120682926811,127596536656289436381,249914985150582943811691784691282252511,4377674729290289191532623603213304697575,300614932835631772097724015685563486872149267177,300704130371908023855274743144660361409881805547,1038482426519775446143726,297762730957926503398663511738679300847,69927249525980883532012458185457,1798197318386,122296560900822831859,142011306764,1051739561584473791107853,576495316749756603471949587488772895,14179337922351905,8451390411280832438460289844,37484250259842012524943799266415418,1845984662332,1038482372476579113145149,1845986104126,1857798705994,271180767448148981820602349381258842962,126832664776006599827372735870562077347211378912938997309420812015555311963619648537203541,117432079554097222486,271180036934751020713509114522490377048,244597423456874819511891398246761239385,1031694024579704590013276,133425566557,11169720492843011442386303647943664344496985037414678646504523141995,300707315805657138352263546232701804579202896748,2308641085631612934034811810755975228691312,36843219267795362675362925625846765180785535,244597423595527730689330853911855600512,35977519652858941497703760700369734910186371,19778841098936063250146858572411637711267086944081908614,532374232387833465962916436630410119,3070233959825051595828614075272,8451637450077511537241461644,14836409692427149,200236474558579816371931846038268112725506325451667,6099033274804232426413989097672454781447979804061947330968061976893500994720662,69927251863552292394157164565400,229802758305416460281721739914120321323277024082114138974052483103061203588014,1882544196037971690355129660504393765193135749925871867812180724353086548003099586,4833217762395335503453115126723,35977503702122992078713285854685011546051527,1882544196037971642634894896422821421345701219978078970424244737799251589404398555,6141334108979862261117125844867995559368927437483825326394477401398572420961279]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 50217896412689788832980193475105739334441693401955497394470542811284121404804227460401787305041912664054974792084204683386953552943382049272122812153036326561964679070571164683740497162519344997487512950586170146494096172314240520183124438806810614527433810524999681120836961703054090503249220178980475006158134924166833924955370064663919864843406731558367403555847110325194213732423882730407513805039356098022004804891980766968803802369998570036304003121694707905072951115500157908529570075203113742445500443459080927988547277875198819746522974961957713124662363617552532066971185874661746871769643154423900618813666741445927124584952589797709098892916046715214387717494904922760481445108089902559863654949398378841560140691922334269957613850118849072087692367376392387558688573981136318903392071357611302618127457402347646522368493165422165569100659274443156741258447506377393634243373107120555252710725777683395505286821213645074396445801298345872604503864830516387014067461514074970120688162974778584842863770150891215724343377202130927553329512302306397907547016242380718117533403369724820916096560189204090122131812733840839090746620155236809625505723852049621522449408078906827224119325266086212976781409447242588552756006740603547250550244462224430532532613150202790357567163059010559535870024634816130721725267952399996770020967523237916528880251915412729217929597186946308051483514613512113909224520712467216030251039158048038655145877364258928159593376940829126575365379934315378956235372065728159217084746852214977983087335756638217159400306695111634445970647489262612624228830659530097364407499291944852179460319359859950649376272110254815229019837332908852372344414715001362356915719005676196731085676657243673691895093768183277679342336589794125329260230057442895869734978495875700182986507873034226899903415149696298223244696886122152738834582944688626156466535956695786051911833655032428705432759496377855136362170124927678843789069747157614735575533313749824486646791678743139778771237659061474590252409664731834264371280332412271511761909366685102041926016753401179054987148985736899270472833745853752464862310532785708332702640913024684587046001740157336249042799524722138155332343879074285061387252498751169270012672245125778817589839367853194174219301918009209784057088460679210529548773470134442951168731337584159809678653251447753506246782338586932667162183864587806601482481725025747257361932281624345208224838537816278152996065049223209141692665843011979948230589715726821529097423520392475660196149076664626275965118980661926644216516313501844480728361686512993770205648732915407749549069028000003777665406281527425335001091529704283490892325919425390338000074525920356360938959551182595152281323851585869935003478777234443619338060967008163914870026901543039430121473333810551652592385107906248114204126804163177433564123850421504385011339456773769224056697803906629421869537684013227984862196739147725471264197689294177651166152450388852239349274683249615933418751230860087375519942925902340262845261914639073722952692316265698360203252778012880879581536998218824288326454797069731791079756668938932955065706893252942875727669940867265369943850220459449157895780183947330662955758178217992260466171138069982040552513317047912762934)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [568964071288992006658562866811235526123139481963994467126860783911771948817060644381574188602893214520358,64551381168808963453445864526891,4991683760158820886944415487020,25151445798269497118827035401327662,300704310040997758110783451806453085383497454639,35977477116265002165762120871411181856855094,2480175192538430849621348104074717286863709415773241,128386078372599272509,35977477116914039273078974324977493898007618,2480175192581986992587228227398029236614975746839622,300704440709426655751153421742302339182490653804,4575714142308998702820921644169,5358039045545741793034449818763,373572926939855612847598104789332007493302650327950485831642092688,124314375698778887315,4715995398491629461385630933022529467088322044587531085936292831483983193259900781039044666282118613049644181,147385455767,559878120757249813249022404493907103,2480178047120928547472870467293280085356514843399342,2177967339659789561440058879420840522781874,4338039321449963725856814863539,4337971620718603565688125330612,274454940333379726998607035,4833217761362263787724288038076,421294367103650763676086441013646765377083013492206781189237249224,148459984073,123918058931033347275,4912455596463784758257938601164,297767842154853557047076794422966359246,303467979844908465599124691,69235813991036703948121926898900,8451637449356935600889205973,38682441475266792854423040459743572257477846,34400759434139228051697736707478743,29857420400348812579478538015904984,30506536735829361033118351235912921,40891873363221060489675868710016219,37970849813664483375029323816408284,29857420399141067405525622757692637,36997363477330665144080504037938398,36997413008230420575052420924675295,297767842154857184562459473043582358752,38620193939783666787487944146785506,3307908778618033211142551573733,2693854246634682870958395888872,236621000826574076888484617188686304489,3644650234838908665829292250346,3248480404358026903089244673259,5070913132336882697309109884140,3644650234838872628229737813229,3644650234838908665822849799406,3307908780684086572791647114479,332327446071478709594743429250420479216,3723878398533908756916214699249,3723869935610413541557664486642,4674761435005335321266385851635,4991683760158784831759117456628,4991683760158820886948710454517,288462110706147077643479683010251003126,3723878398533908756920509666552,4516266421989107470946063881465,4516285765982812925730270483706,4654951975344502349295367427323,4654951976229964090230274462972,4654951976229964090227051664637,4635142517454610866996138087678,4635142516864261006841076126975,4991675297235325671585865274624,273838817444890227954842297307277169921,3723878398533872701730916668674,4654951976229946064833425904899,3406927058127680724413459469572,3406956073380423191238183490821,4833208089955706870690890388742,327010534009101211001715308070612407559,3961620920271913868842934473992,3961659608259595000986596545801,3961659608259595000986596676874,4833217762395335503445597885707,4575694797429831507103957062924,4575714140242945341170752361741,4575714142308998702820923479310,4912455596463820795857493038351,4912455596463820787054957565200,4912455596463820795857494086929,4912455596463820795851050587410,3367337155829644687171580990739,27585315112239720600590357585597716,27585275498158020602459598824805653,200237143608161020100471015685572772423209382810902,10125714474249002219938788087332641783094023447,24442929023264137740714336674593275479185659160,1762224018714,1774036620571,1810011362588,1810548299037,1834173502750,1881960846623,1894310384928,5486784809631421341623958738209,44785719597174923942692205560665378,44947978874004137306083783570953507,44461379309302662587322272380753188,44785977091124784314196519618745637,43812421430149504133847051557016870,45434994447018386152554990564087079,44786076203709068153779755927016744,45435113311025921607346067968169257,44461557650050641426996599906440490,366887698549772077062344155479580448043,350928766912177922148614973545754596652,578212002633638396551788109022762285,4736722380576216223084564762222084166958,42837697076396882880950791602771247,38803245693227757678421519636638503999542576,350936555694264008684753275828303762737,146312172850,146312959283,5397653126802873961831221794101,44217812128272677170821682524656951,44217990394058842542234905365321017,44218069622222537542325996582737211,44218049870799285927118155486926141,44218168734806821381909232891008319,64551321932919595932099828454722,7883151592712914041070687557,139865724230,139865789767,139865986376,139866051913,139866314058,2836760639152245844196677129530331121489228,42269789607494636109080268566762830,138791327055,138791982416,138792113489,343623854507069263137482427995545343315,145236923732,145238496597,145238627670,145238889815,145239283032,145240069465,43893293574614250444038526504080731,43893650181148394655126076870432093,359576944572955039761373216648038552927,150606419296,150605632865,5556109451831402637018309694819,45515886342906384077954306606962021,45516064608692549449367529447626087,142551324008,147384407401,147386570090,147387094379,147387553132,5437267208060006130627993769326,44542588175880964269109152603313520,148457887089,148458935666,148459656563,148459722100,148459853173,148460836214,5476881289317138299424765744504,44867027501375695995801217406473594,44867086978116139380684467528078716,148998231421,148998493566,140939400575,140939924864,140940973441,142014453122,142013207939,4482841781572202090898263411151802996100,125539552712201344390,126332283006326478215,69235813992955435547764557419914,20449310455425031662874550705300616494521683866974000524,20449311916926668993777793427539107637531486678927119758,123125328637445150096,1372731826972375538959452202375223588527734116992596066697319828,36962998660951939142250800645802330245305751,124314472455802131864,558093268712135992523297119877666202,127989809983096886683,8615846824533484254498002332,123125280256248845726,166441856444659980896830940301525792470927510955248234632609,36843219267795729181776880734129774940722597,36843219267795768795858137866298572786439593,20581011483220649982994585236304082904503623478216332715,554523564621892117937061686239761837,554523564621893003380777224298436015,20712714703268724299469483850665286029000267307388343729,124710789224084608434,125539504332078912948,4586521565243464228630873813984763254199,1390408488780129760895069715437178295780592351131735522919159227,125503519518209742268,125539552713275217341,4601143073207005451210001295472451392960,4586521565253371375722615702271308928451,8424816474508384708024341958,127125013299914675656,127989761602974455241,118296880485785015755,119053577583770801613,119089610778836276687,120710959421247788496,298652494480750430936324188882785962275935196627,120711007801370219990,4453598765664926688139461968050586981848,20179921359580823556425601452114926567972208211811997146,298786750894781312776087301023970678516867601886,2967424424514961720574726897470906058249697,3010980567480841843898038847222172389316068,4476666850645769824497083454950,4476665639506340921022762554856,2308641085631612934034369088898206199453161,362231181011123784804736582377740342764,372865004977403111787967038859983099375,367548092994263448296351810618861721074,27422946894268903300566948704785908,304413576891686010984105447355374999031,38620203875944978200125131056846329,281815159004980933183323050765439997434,281815159004980933183323050757386933755,281815159004980932740529128797250000380,281811264752620426047860531181550573053,32291636405231357677767748917237247]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 21283602227060532702134630711455777876497261364884361906894298764256242037011938467218396706230517112362884780422839574824803732677367444707906805579882294502263970787285817849104764272570165268656730808830363571391729533089950795161535934762645807985834813819920107087481581990648922957972937666322494709092939760055161897120422766332646163209907149915039157852864572029395196486951851035701202893450161651557211559626662238079207495542505567098627208127329890442414405382135103784112504387207295681089631352822073076666568370676434518653220128554546294114765105027453767075680354583851324019207264129308136508453699429546497659469729201191850071163086670177611492775318922508395762189191056843195756113197945949458312234364384752995791576635071649846823624594621133294189622644032213952084858115023223580272868613234331250368500578654853125982811098425051386944921532524671890252715406693702500005050756760588727646364380972162737347018523345323348443592309321587895960503906771575608175934441003507686832896518167906581642007267141113389027965041283050576222135569693480812203539521717607453925475856680531915062470844393038440388997707201974116423990018997650737732049415483732300917227807968176904000098470808513945396882520078432012566942062804531323173666490472385194390657994846174842927455209977571397033074305699089556147013567354785614806067791387360638452585953644497114624433616533010417836539203146255319264784265728381806028226468133679430288568524532296350770249271828741373978454331525268963678977364329772230322559395494287888613635493459909886318213839774919562575171301967748232778728023447636283521648598442182141529485647575109950698249211660901267913410587852201586864736811442494649196505272102170755065493792036289554373209176585012712021966326128178539333322591986883145572921435481601739787732322525823725621306606331503616639106058826449026675170148820381507296252939182402460691076948938984032936242702268187433053135889963575016275304797789813561048204761286515947321588111420626459399428974335462369502840733558843139308159586510546557804020657173063694898033524924267155864512935525469773123778433806293672054511291705077491697079264412217654841817064128480830556852543686411525570482708076250603708366918602196625297956025505084365412571797567146563111197020581443436671496025322278752179096476302285040971262848207128515179388958982102171313968973329232073247908517875462862234598300099275836612179717407150667809611692740449772132643438078695806977725700392553353328274125824869786435062750341395906349976561245750758576078225059738334982969249904964328689714703963009923155521791257062474715778374988616555585272166689898448560894049141766576773618923630499036944199429544212167719065912249435315119131302159919672729363298000767185568061336790255694463812293353270437019532918228612513670547917582345839378759835621450392465110758204613468241323168889309343515117587695862413604876147998047084967815958724506457183184997148955318898082780064694651512420877004062424763374466633689861921406464049753529275305213220649190770887924834125068875987510114624817172922091428825365818125170664187126476352589024161028304412784990658486875132347130324963502683533082697521391663713870148393019359345399223652966887127091375863261983790462891301427898634143334420721443226617333413921672365997358674458238189358848635460980268335011882604016273510512279536996688614262295876904010903330974700832740052258266794557555208107520076988737443956790844950027653414578447011488928559906680829789443499087403690170396401479419607693861078738812688318119524481686943987127425851809260576951431095924981125787676293657110901663353883237136507239800247246136033366871378397236340096441022331953599116957815957253294774473120128536119174716075335655774324865307086174227381361608607403536)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [297767842154864438117377160818630596098,297767842154864438560189097180766672387,36835133924360283479665662222243333,37808897577396936539983683141572103,40729594281769365617581106336044553,28234342353514140914939057998239243,26773998937976215624573411356120588,26773998937976510772478590708946445,38782482959815115313539482408293903,36835133924361464071286379633546769,40729594281769365617581106337093139,40729594281769217737377141439010324,40729564567581497429406656335910422,32940752769725387986456499514873368,3016409130152912936394855333744603726452250,366887292624202845604939561667837629980,2940207153290293597214317723245588744934944,3005544026357473576047363135114132470994466,3049100169323353699370675084865398802060836,2983765954874533514385707160238499305461286,2940209811908653391062395210487232974394920,38803229741518084215638617454737763683702314,2967408469316297797656129390274429104002605,362234994638955640049776236956856423984,2967432401262328468139465179081774431311414,2836744687442572381413774947629590805648953,372868818605234967033006693439099180604,40242806535668758144696185444013630,1388512248159575844715641113946952346637888,29856826167367814509814035403675202,1132580026283603082657536178681931587917380,271180767448147772599634829572731311685,88065510182463744664310256677642204225757373273670,6277775275733387951605949695092331403087179853724161775178,51427535046832368612803519966610141151365862663715139806041675,1050913588099670173245190079339332992505428,269850890078505622205132797574035641941,281811994919366157507995793282596869718,2447661063330048512720323292452462393123468067575385,4331965722258202627208587964369940354660,69909253375505328485190044751464,8533844406189608695457748586,271177440578341782070598846770808886892,69691375927705657841269740213870,271180036964486970131713954655714940527,37212347222892514637212996701470864545584753,1051738321682768973371001,10005346179083137239206825704513470441249777844325100295806,1200322533848503397653905543565075848527577961305216642,8478009210553279853588747910,567164715056655078543100153860986505,64551342483182735785312273929866,121467608145554380427,8151546701669182551683339917,4601143073207005451210001302069521159822,4601143073197098295116248308012542858895,69909257002875334939249959605905,8615847119681389467405227666,291121621600943313329662244648699139733,32453915548341664379848678221158038,68344497162750221343874805241497,38803229740869007490613434010052008860882586,20182235281423706842911989988146399549954319536397325985,29856974733472189069246165476152995,2496254565131568479573111000453159198572730101372580,2528404746543126059400085774104601352679874101352103,36711272118320581805234073728503995969935021,7965365632176601307259180719,2414407931161543758671389886831272523331041799280305,1051739150345117590460083,8534839054684247048303482551,536331471165347983835383557687187129,3724005336778040008708384888506,1381570182375229216308706869068431441220845228272237307913934523,35536604094595250968443156842616509,70580908382810644895949970020032,169727544829688739338316302635738251082130911059980134225607,559878120758468183801602772959041229,294729615913700310101699999030344873209300621008,68632902241977182622221725247671678408167981510080862582721797856857671078530469914138708989257553808,319035409532231173865219988900522497938,319035409532248099564780566822859577236,298786750894781799593531869921193022049281185685,559878120776602071095822210579634070,3644632099475280368362979760023,2308629786381926526730311248731898985584536,44866611522087620568610942036580250,2439314167962716772951626198374783740024731,8425041082045989695397926812,44217574414771062262949809348253598,2308629782568823617723482925987616550819743,8424816769656296485252339616,8478009210553350222332925859,308643157537002692560167870037834341300467505060,94225387176225045085460062098079567113825109426195045642332581392390055,38633489352895716799985723840185957796188573584642999152404295982156635816032379872109652161019468330780430800808,22068053987224314990913578076608426,8369199393371902084001929131,4601143073197098299838614790882188072876,8153964553830844759970748334,529029348126754341461529853155186607,4333299087964585534618404165182371764145,124710547331526498227,303747420935432045086235867252012619700,1041729107541934894618549,1048517509358860717889462,69909257002875335211928843458488,35992595757355259388912373816960181220775865,169747532535443707141347871707131304290206410843286199703488,294816913309251991351515999386922427572499355586,576495772315336434556851234006439875,8507248038050211569595914182,38803245693227757678421519348375142498998215,8507248038050141200851736521,38803245693227757678420338630653635521320907,1051739150345126180394957,6447142319150858909399628432974800611997187593574252355979103362823398736631772,694494991807790821156140226281227604784756183474116575,37484279947431151083997409745246176,567244099596145945448374876422084577,124710692467061364706,124710595710038120419,567245862637950685594807562069448689,161562561265188049732697185686776405361685330871850929068018,1845983221749,8369173125208409307160057847,420286133441956464106606764918870433754403325125071487971814934430572227781565563901951]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 59175503180704654387341983921729998937433641196921006850027539444527816349046023446779592981109585419015536054166671199508901170001919623206439753026312308270099879169616237379760813141706574408712985153353048311233290069598015432696366297884797611573951455287598240509214169904565998257487758350517538410876609732610107844007140565214946944802591660354919981171783592603897293129861139595387459134834145738193524188832660298498027674273854030023128511378107650157880442065408351915934517616684035669559566647117943819444761212956168092258084162273758443876072036229126818883451409287422346902235306974097386308129638282365687168386509191262830656499148809456048541638183570880029025465927431224303467967844820212336266806996315171921897525325360234401818610393246471809470178226761148416147430421730495854396447760546227199104955380013928247194252671836613031546976537160455955690865382540946281714368500713307149910916751725256117479318670706534996806237696141730652362712336821034781165029575250890834075738988908910342204986099497087262184205729697408244652281250228538994725635464826212856109631459432418561017726869925143301627960485978744223966606946650191480801941731315532534015885575419234835042259793136115545141882501007016460587908082657059992962001710251117989657018598625221232584855713416298761072090269201082690647144186723025531558638459727047213786450725332156718857398289649148691079492019387010652820827161267325351123927004145952982904908024084615596578535299094494756083872765824799317775686645814276733386056233430866116289100025814188050386112388877411703331999672149020897488041948934432445938506770292795922289633514374178933044546022139955670343529584965056095469308991821835735307526186591628625728614843735645688089477485763434294544462592834466571902825683476671175501434940936469688514319989843589549633624578336336535305642063049034811609788965144935412911700690170845060118868030606001430976248126824134904253707679666343008872831148631509698178499164730004213835772579330939446699748421183931116097402361046542438116478506303666805297643491326072492709726544242410360209675745316084386053490193957153294636201697871712283289948953359086333394340189594949534918758090588487542970615536060689769048134751946952208881367704842528117068227222964335394783258627007120931599658558782607984915897678017386307620485146160256119467062024471173181262527035179444494315590689004660144242792019165427901562314739193986787516570603612653347027581070498842661266293120576651550760530025235560927027006971935891481665067179368941112339087101371163918802273595639955719160861103673647679913542125438203025625913606634259013814522194186200151658661704598172214886858141628366295522696593837218496745123565623266197479496057701921206786347942093814991462285894673503344280883032071452318806057836451553607922995749291705398610671557818506648868065653090639721459190874730371966050897341409412613438334352463972773115356205537083001187767319081583263467284368737161216206668790814015841002880662417373262286334208444228229083402206572868973168384451566643013299337788102406466775208910868701491263924631232043966050533773818789919741779314311034664420506734902204268209143641933984195862904309963056732138152520242126584543021325355226)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [721433389630262100567980574853282641040680548010563585,766332546137031848880513641649275036215327231887808516,93319105800649903660095609490057964486009644232054923029289877580650511,38067225435891838160488710591369944214870033,6261846796260343450225059315813221121316085315176536096192010546671995930646554,68560266232704719419555097450524,1860289493077123299001772796594175518287086490133922574423066348621694745090037802,169727598725120180428349633062541317961764806764268441671726,4677450348870318467740678905837886707760,10750195224851652970192670477069933422734219316,2529427459355003072871142133728968144494813825046584,169747533139772849998264997498480421592942347394256220559418,5909982334062489086509234271563751934449764138634406271044,297767842154853557047076814216054708385,4715995396304378736602619008650027239970700679234361655043080395058212586849947781839668743058605436026591395,4715995392476623133077488575965164030924361205469160488271126681437127083648702461960001598185496873263012019,297767842154857184562441458645072877917,51304740085845208646929783377734732904441591527713388653379266907126482786028984679,570911811031784087508575155484432744,4686346986182329830994471223434478062006243790158273638847717048429798358929563437393082420023040075832757497632065611251979491748,10750195229504924530900638385899874640948468137,3364904560685934973369999876608938438161501727754336841035111186154743961590482397367998902,2576346728820457162630380851996053889995303464282677031327489582243527233284144081202644952191373428708049752621399833832976133279685160311295]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 455274573949623595819003488787694811722949619570657253800015709407471778212764457122233566290710785929609134502572611512583747626338150945033332312510845822848411300823763845298202609892072107657937176512235175627095380520629721155325041355654615152045178597718600183267088237866206088470630443922656732322724661333422543019484631639241307637830723347372331899406413032713818680086574876040001688588662216313603782524902040378224779650128987974796848301723541237538131788301066425398385854033992841112699058652104167776751766100355305633786041738700390777801887182596310770412249370119877220350097803869696864426053027623150846652745917110072094788439938549751225858309234554635971742568885683428669667034439297992079633350756632589396640553102915051500569956314424733110819268563042533411786962815550081427173801762179712974878056120884907742154569186222431604351129903818883675754849534371786093927538187237216649615358302333160002754523701866056219304007893464276612063636416962239645340751472189659867145868617630149242868067613812589656543778253361022494551498911755496587315384861712410325158353604758666766018242777476847065647650525768635680551570422197506556188879845724276150086915065769301403908954668424680398153651809837415044802260313883556343255619025948534245955475606136106407960817919570130051013761319014463781914765791920161951755115757605677002034702665207299610061211806887853610659847810876744716852627592986515595582479385010415176869556619437835433298667167781652331413882476490339359504364008695076467311856246024671102396546781052721568162007460693083388506746601741843992391830005551002585265313256653146350797003139275653012032349193261362008164050396409670877169363844878855256389920497147521239336180527799417812098087135361484908476688300990282206144191628631408486408788361197853191577440564043062415325557569871074536578075115337560509403549100521468985671072971965393592879265999637927282677615397940700968882964747618627481412575525946380282827539404515674608631945835254269480908041276591071561902962925873611595290397395904308587436758062110048257027285178816016581317845532936331101870501603103140634648482438065477616901895533398787502447660814916363391608721482318314771523273758549858063161119267341222430434058196132676961081767195244884491463821413143028058695044522327213244313408385539468363898974847287294174709355573558169737424844882038804915212879234295369775371841791217530976208273951102159187154557174960066186403838721501844497793950857942671765629213758768304863169998263393269254232148304706608143088390981748186359340132178877980989417307355056135634013581915193999406849049796731533513714500680096286493875675635537999360625313801702131085709238159545788213468387781706466312075890205961964172112824791496409716624335697071801031211436746690792114670423910480033993279951742)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [5437342174301557785908100209233,225978901399467791160198382917081766482,69832011851405051812447178713000983923159563216210294473363923417949519037165383128839188655886620147929904871683196558126,570911811031784087796875900380322607,38803245692984348953718776664379711219473200,2444734753725736317776385993259233131207473,2513356830341779156663386094637692055063538621586227,2439314167151420385178043998733847645297460,2967432401262328474184832146917868686908214,4715995396304378651042631972057117772808516393340788326850572090581286489916364654925340108843833150618573624,4715995398491629375825643896429619999926137758693957757743784527007057096326317654124716032067346327641627449,570911811031785120832488057880517436,570911811031784087796805531636144959,138254397739697641925968771811755957056,20718694437217863688757853893666881780704665353295338306,3442493784788407049384736431888404995132775001810066253684070064269712670152939848507431751,570977825789833797331625842996747093,8533845291507447745933613911,70581019604872646338391249361753,4697647407376458095250508578322651910048009326582409519315053215109999012952591001266967266233701787876039519,20718695898719501019661096615905372923714468165248457572,319035490661869588324327663928788130662,2836760639152245844195496249663844395686759,2532094848803129578217708060256847791480559484532128922092659519262847182868316024588940462098107949344111907445210717032,4824438933838737602321130523621291801142238214810780128431403043190478096779806421520552884426719399291464648553013455071345744751,11391492407305896442882764830329341367921099149420766969143933115249,304309016740986935905390703841232229228890211732045508218387627228846950240403259336105767221679380133168213267414315591995771813873425276,1419776809398912474157364031445951403315816874537282721688634337156139680086543241248121102696280979438413665711018268676387485359016,1345570930485746320379208107429388112855041137382080737544805291,169926008843429783985468730107326174241383323385748274774494410369679708053072533694831884295245394788089591026149238176806444021,69691377136631531492494957648886,88065510182458427184419648111903817126993215888375,562239914947320467085523601880904027077176600495322039339654207120393505306554764329066083234262888324091,181450007137580412987334221459805871103]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 73965664844950612081996253326506480698364774626262435018529517019978853663289057053058091627761547723381644343066215489960436435536631867379148145353314346877139254474906476266202817330459780286916238293179761749414890683288634103127634531339727547939189502539956100345367653700991986696475093594978420359657960725463543842879691727867026766592566572434321894594146396758084833445058197714539797357580703558022999755740922334403697227186599574216796058415414944511593104703574534158369573975734979387055805738157568545389484725728945508637632629079998001885360118326447330867734157332740272140951609956304151994549276506120156594089034329410207657064028220435533538813129328156664190232516402926964218857635597450292303575537713887554905003255348572712618838098931605471874775557103727041752730516125566446152884928772115059045835970637635330145998112575471136428686263541326620285746634068458415190092562347788046709981317945676794805879539795281909195250141649030145028312907682001360131962623540018791079986303321376048649485133100022200587249844441035547133511291877435181953871615823026743291159061805047723293419907137768995568071691830385161845657165757320754388534429379701144009732917198410013431224636452836782527241588096342103177107482512337855301885896702231330965542074670473754712256558717602744688637612478169007600460494961169646443989639753161047351120872017213099724251994477321464132606254162345543069355807129062038482888134564801016348677823117046848753820464058434276320941348681296739820785689712844293091166876532560355841626130334303750041202429793757667098910014827178007213051577599500348533058903605111448174896814555775698785993314274462134848027697275526280465176058090116281734132099152381185285781677172069137245384584922078103647769734978970492167256616844920534110614278305450692869618749975198060781261463607108121644417477079160234194657966353762292148273990166531633744945998101765940235212185409188943557742382324623374837317352898341953227690520815093312952055047686875100729764443031271521619560638792579744062193324070837277932270208974233569674923962795567642610432785620335117146474573969075918934354737041921059802709761261383795995934518545444218098017337094842133959468578726299661988533683389610781145858576671448453586321492643964536746002648422078453099114480980453705847958642857605464118546556624583287563286515101268825492155574771118736494343498682009257295538538322809201727689871079457343099955061079759675991847802461094971925991849580833561529763704564389211777405477916557638329300870731681571365142611146123736601614624242718621534881535995016660491546111954734713310210675211205838248008631276516512519917019757472484645251499468861654045707273239964612063800556141444034852910797526940061616272562196256799866011454377456070741007581889379551328257091870093370226871653124024885575008803178040111330022411383939260012932390107601226183100142)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [70581019604872646303198287338522,2603980011265027247874289103612081790124677924920386,11419114134967865321017102849302295969125113115,38803229740544459223974146615461553366277486,2308629782568803804637782431841925297610095,174754531312855048850378423954108767969819601805098507279729,2601932724860924050203247831804495163309778690254886403258289983593851,309093609473038275583291997658899782402264035628929119178397125677290202134728757021543549142776716007763998310243708,220668398984575424452448907742681636223,38803229741518044597930287319503132826180992,20718695898719501019661096615905372923714468165248458120,528804409455347000355622547974364553,7880733741073656191928868234,4391781955624184819130839045767553981838,313862054662939795986257278021062068255519808919,291119349327285688964126331932235636122,271180767418438420582623331999615294876,362234994718233369408034506071582580126,8151539913789796376506342816,300704261041001535493537171459701390906553900449,300704261041001535493537171459701390906553900450,366887292782708737477606301156369898916,2967429076082324603288062675563905038327205,4511932579480925304031410861449006652840,38803195180940681263826167051461951029124521,330331980851130362544312008465672576433,281812643986190080376190481306280533427,281812644075321763204737861099017477569,8615833542823565050775150019,2480459036722801457340908011232821476273540279934404,20721134342616278674781539512696564005186690318858296775,4331966777151479587148907540714623180234,20721134342739961807856332660203071829789325905876852175,123125231877737225680,109483639944551064166341297430309831287853504663981129763659218,1619390228035835811047954692785619718929309918994472410,8369199392813455730207989212,8451637450077722649916710373,69909260629505039908664060517864,49983776694267837962003052808898025328976991566852881620705318047080963659043380716,93546855044315597540702737833491699019317717769709,69907498015659915682935819312626,69235817621356081910089396624886,70580937397474190655024633323004,8533844848983805534307720701,4736615763850354157145110363370761068031]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2074975078084608322732672222360804645161320519053062685803508206050286977623524709309628967196958488107791459286391306077165192252846332803138952158612113598896954583991624622818927705250315513784960736416117409741952144769622676766208287538386663688582072925757362230236643694084345297485506136640243288340416319917917088067796245386043057410960752522214178055496926661852105489746653765072135441842894212352457218921254288461734484626069525803425465198375018366709352272201285691404924154103382532059182483416332197166703685616448590218835306908845046028086109978912196598897944365614917881366059719330184177083162523475584163486224705955974533285081573752949497950173392131515871274087334316398083534649347830104949439502343678297667210738198732368423671921411008668795593333579472892786783403812959000386099650192965040587301222006530505556788384835479471254216255223613981623834197923759547003356996549373819994168769506176756328724549186804520936879505141409952539590709345587590721693495663914324334934574342244891915181614409026575379866032858279440849314643549723634764805651668349006313701637787903777194298039842637507472275819635233051400531060410654308242446641498063850780231068234085459393467334842670884080323772293563974377723687714773799469956217774628613001050507313474673084150594383175010645155770854324383879257986097989053238268725881507434257233343553298145100688590980932144386291769270605271031328357249395243357718399042732793960207300666753009463213551645672894850816493529400827308757860664230081461594150778339608808923806432598411381078007288908908348180791369149330719656127972692162918213116364898387137331799552362320624516584615425133795122566501887318651878818418078542184077772063211087891552611393692145074738328621237451921709522157373219177685873753535593922036980806628007834437820958944149820050614344519833656576529197976341839297777762303295941931059290277181264077096551441358398765196721620847658809466207307902753500966477983815988488363481224851017420947900518193286081973945149466265233070187842982840786325390921171712464024121178856966552590183048829970729438929075598025138250143585805196560907277841829115548228343971509897334991511387633827947681434144317145075110355710233219987725791047300656927496918434841191765424545130135153253771847141955800029868104003822107904046749597493355508916545066024661970288205031798556817825299618001884596478473073713937792943501902513085915265941381621577839356338129907669438939342532439037825328726312557888505054733738654039113497984874917483595344428370437519421550073165561471351222916662610165979222851734043777733099312667559047843385408919761248321510761373340427682768073071614864253489430652273822366029267367625069055473297132499324864583187453558098104086136940594567238353829816748183080844618245800620811210121681361946306293529975845426359011494549107096272120341288171486028781076190635362723934615992655149396929103117226292582790676758170613412951071175516576323538215858975034479625981)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2480459036722784841422815467813261747230369340562951,85374812417503805733884641100555489375874628401213484415983116,281811264752619217122040916552375868944,528804429267223776993679060678843940,1807715524806556623569712538094175615589926,766329988865945770550812993391944846156845737807978025,8507037007568299095548763690,112699894481118265230989727410856304832481284086915390269726252,20179921358956402690866744004135001494863449281198661165,36429743221399931334603841064672815,578199712603116866558250497722916438,5476956254377954201205051235927,85374738782879459062598767858104444034156001852881192140775108,294727536103886005338456563266032829061151170253,111089989480578748967624970113891203107748977127343561655983823,4736724327786591513478630894235364531949,362234426592839871549865009257445629721,8523184196511080911075328434638371941829592348924390996203037494824631664465276984344948716542925098484002184230969114,8615837084598515163938791195,554506273035526762797588609878531869,8606913459678419175846871927958573103610049572725810389471638734012521159122862928554243644082221093647020362119094047,8663553843585736239714523048102529548454851697927104469056814405781124384169390168808151651823618159880679889855160098,559878120757253355600389289494290221,36483881088326772420108729667962233527574328,990375618839093122341064474378671511451251593876825906475178983528829223386520250006790285651820839447566986878782,8029427806362546192351652786425370548434523176752569399019230751462216508884930278761172643949799116551934672612990784,1053955363639946335486488493094952443456366071840871942014966764710149186114422929788239544936093297776047530549069,166441856442468040765604239753819551809475003621173679464275,166441856442467773156661857386341853380855731840835607699286,4601143073355558255924246935057416068952,570896480361783624690214555511234395,37212167762996407835445112244949167908134750,297767842768886324823196555219233152863,29856945022911246220119567628672865,2542211317351273649859514751976107391204941600351251030423292295030403412858730595855221744164041983707216317504349642596,297767274564311812705121484557294509926,8774371986013129314958803388318710746936811997334806750085128173636237186127299416883223615331217052885934983054729078,66682525770471857215387501381205436647976303309603858398943986650911565004007994119913862745118367719556668004335945359225,12163225639456806666106807687321028589210034975736367390605,10986197228342924286787617184596748586975339689797804629903,1048517509090578806644638,29856964829951874786206165306417066,11403657894035491581968856714713994081369900774264247295378888843015574790664568017857790189683158802697443605191226373802424259104055260,36429743221399931334621433250717661,1047464300103203888180731228465423479401918365742483935989984276474837514190512034575449563551204066594196844617704,430901813988977347979563011440202488238574702559089651223495773123533579352722979464304120506577205064457339235782549412642208842667139332779589406854233108530361279647511060479]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 35316453700819013452633085497843471653301977276508790696205590104843221459662561504137187811322092588139982020705715185887644330080173208151574588609957135713595472780152278766912916847166329538636967118829456017662409223795070287109151542502332394913927790507576129873947906234304933426004517752022380553317515918957068432991287643269498247861803685167649539591454739548646547235683161096921162374529939275384300680529548288024785145183599476921808296326363414863707768018223738285036951311325032910084120914136431672322878814019565417282149718695166057840873864867269902611546254843761358328461797300224814728851917764444981861911298945342957994389563568441192541004725480502996577249054176861476458030470601379638487728440522645656277170518449829497285427081968131301136733106996372166730404434251719248902372347044973593068754667204049986522929785597084634170900907831232455289369970923685845317607899205210100237989313038720520839560208480866735496863160387844537646794607601592827186334031772262315553916441545608048334497023029222006046953292143690375440735176843998194924064470996284932679069365850140540040629499531287614562638452319281198523055191997641806135309477436163811894199685539625713167214638806165330935260040769995808578058224591960931701633733437373150979806160892596028313344493278421706883974557738412552352340018403381866047550107312736701525572885388342779526928575455718573254132029328196549214406987165676828229754715342452824620083611112871013138651510800660865046126330638626674184153620775137265029730830232404802204893156187186127244646096912006696974915512753932884104564287704022620595965226200484476557140441938648728142702091863307717803277262705184934586819433442155587555027632226601382986919469851431871849956694242550367884146526670144755924231415830351236191644558533474426986640165104499094990832783438560843348662739451656104180559503364856301272102565042246577090900298354646250174727922907426814725005664454491265062132622762713805106623526855386265477444752233718562917168229451209458750297815660394890962890260279943432943322070653592915783724273798386135010955108109860520245935289705895092775909451952050578391091437102225344393808089205279973755225181147337384814864195044880178799590512715339915568328068393725052453548999893725305568470816958753536002565445306473489673807477016463020658485688025246621484208777194928317627663616148312488975014702084801799619528313908020333681957575284702930379483549073664795301156369041687732335979392919786769950529188531860237173831095836298417517808302398871182537262658264853622650693818255068634677608683874787168500278875006447981404599576363946801203828901200156872453449516725649248761971854421101900964750844713587356538823152990379357014384916946611421718356555390720193430648292505306714455858357999349290053054168383010803102471693757518764749759772680392375118184161468580178641528857955882983495465657901048558707976510836783274154505400989074044382248380353483050255870504431552186812408)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4736722380526687740442578940262826287235,70582540413481177699189735727237,2439314162932590058354257566241443509444846,10750184348445281331092560186728978680154956015,4736724327756878534389499069343697641712,218001829662727834747757170540064907563,1785882288252054406883970969004665204744493,2983752657563914079525605433753552681410862,4736718161735923005690545163067522949423,4736722380437556057614031569266182365505,572760915008339202055508137424527688,39520866889390537694859460629230832548748616919231181230020408295827478997196127045379818443739672583747800037268894640959189611028814,71193745187807467917389467090394222875242598660792555389494890965984419558478090626853582638037466114197109542622314209615,575849358916059036645192398305460764112224974676667215755594722048390779894057301460659443403243666165872090923608407772602704,24759336080183554995344528889584364251375478048400838928389188921388618260235492890396558734745427074132360603643284966474295849169035601,24759352733128636790013121725438616597882465476925816092541088502455929386467829582554022158246467029938354879738574789714387446624526674,25440764037155768249903112795333620848839004252570176774054985564187778719074140135672326268290620372651569743744449331527076135651352916,24895634993934063081991119939417617448073773232054688228843867914802299252989091693177682980255297698480997852539749698076925184429891925,25077344675007964804628450891389618581662183572226517743914240464597459075017441174009230742933738589871188482941316242560308834837045590,2415508027308756684818763802231373031927899413651799,24577626399109653272707197937612363117787067708229009413318816371593458438207143409565010972066986182742169973241718421990912198761881944,25077328022062883009959858055535366235155196143701540579762340883530147948785104481851767319432698634065194206846026419320217237381554521,25486174804479161885893852697472368785729119409088156988670679120569257548348890813722749785459190639693123125249551144407830450797650266,8774371986013095712499057815790612040975147431671456102746195262204297120118078556376473936988995512641273214934294875,70971833088608760759870860883380360525903354429716985771717643936039976496917302716660949174239491345145071019017656967516,4671454717327538345688273648263120995070296844585420862894076926092790671506531693468885083707858407646042285273659250491909054813,69610099752507325085459884250199070716569582983665559031223115029588450960462514655010004506529848014437277002396101353825,8029427806362512589891907217972339595096544436284811549013227304085987288086249426624737013322725852099734334068597090,86955782183631735634058186407539383534244167720556150976803099258693723899098308252554543976417524098351950370891934681927905546534163404609305641591139,4763388597459166841285968058450904181684351396743637801408752101220607335382619812184852956204510450953782389229343123023138496868,281815159173340778526134768148231233893,11770990589345520919721498110299158686676892634053702852966,27585315107403574456169878897959273,8523184196511080907520778935152196502967764093822238880233003161306103232508702941035502353840869834176601155006734698,8577361955031123316437662615289893971949748735319128869401432064736941099944511605626196969941336593182710268493406571,3644646609242095474844290687340,1354653332519965523991552869155306740302214335923748917821415791,4671454800191533456953719210854433487276322421281172357723884776350743318060445455294129127548283557881255637702288192130821235069,1649377704975436536597288349143525396202376767197193886081204728177409143731131772122880315757082313848261156601476231582962421079060955183292801,1392033866180789957292360307248740372351870127455030548928662964075255909580318534692536042792604057461183839754904359378312300175752,3724005335744968292979558850953,25077350219670266318909968854867241263342490703731517322174547606332999919870917762210780919165392509666066541291731759081343294149599665,1038482426398829167845810,35977477782177074272853764230447336079335860,34400878286054996355003299541557685,362235157135993127840170233060392804790,34400957528725801118401359754043831,36348613544293647046421249882333624,69691383182590831029883487756729,4912451969686127701002370326970,291121621600943313329644225852143149499,281815159470450015469990678557334184380,291119349317379750798204060474693231037,30506536734620435123429530490544574,297767842471780715394705284837880635839,29856974733472189069246165207654848,1393934830928694497194470436540588578841025,362233209648263652449639572424784388546,38944762012251705233224636356895171,197679471195780738166527039363599193942356622680516,11419293828651806340417814676939904664635187653,93546141218987520819191039232415142353119843459526,68258453331945841872707645030139214877780360504157432170259576394680365613298957718151413549290248593851631430089446629832,126764632968600560073,69017936546041208619382311559626,27423036036832064224478404014088652,362234994638950804198923845641690587598,26773998929514030035176186486006223,3005540701177430095905482099562093550936529,3054541362014045234644208043032268173386195,34401264523347253393620483181912533,29856964820279730287415812662141399,573443287033259044830384325700458263513146422436249394444270729766277677182088465348708811362955809628632,13612335870867111473827169019217744758715420848012815172412672529448538492664318920829616355941490449184148744007347542967035833575794367614926561759,570245937177465708794812574255145422102930559080532483234105760387485650583940168229720887516136047333358722586705219417121255,2627259828078297620558809510227600026474779084709810132963514456116683854157355243388847518544389800542034227020609345720258925417166834606569,4912451969686253803995791794668,8533844848983805534306935278,588838156498144877067055098488110038934224467640154411242389252605393110254382287621671746510264334666814111698178507626619377,570896698239230686653231712162652658,583287600298283480776603021884455299273587630915814518082804913136416261191887039800047946634023895261017923412681331421848055,71879655310622155934434143334363035596999803773747297341897736542222107214057390293235171889500026722966014993606601974268,4823762012526696385651362783953135500775944982147185941568957178820559866603083862528051577886061413643845627505231683010491949567]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 33534217415141258240616095395866590487278562094850762223637139921596816981796295545698822196420896945939149827967625886720068537874375923474429322521226967859098625107642926862042448325442124502572393288188402474166408405281352238168038318793991565292422892328361698388228494442927649638421561810488277523501086608203852672081951027859141959014554027433646946913957203940828356996118140203995896299170035595024872588641247902602434293730940909616924628305170258736904178717183705256659384398744962161212829883999800357990722693469217352658953737923801203765733047455039211437710525857161209741267420951786655734897112727746874121156311967775809592928767832626157509563573038009297197475515255985548267231605960945530923196431556654526563390979511360530802281642494476451114772090024205486403101172445233891478142346686949060999777574884101713193055101208769585921006701735703332501408437620584709852768228027116350767952139751271184255056307010193207972035905821836228884028225456556184678883108364078487693611383588709869098341768464214683349702732904971568698183518543769079651389869379638222860548312138799024714971016321900198078153506127601302133721546755271571390333207030051848669517856349494013066586771670295143890409986316882192645513513068581983442358762009864045393846632130643022159668444907512488685761270601569469961060644393315158172315550001822011593446969864159460790346111832751233633964965279317078131859937462353836395186878867460930302962103775874322028466547054388952578788362968908475440565134616214718213038441406313095613667965895015896728233558109094732996628334939126205558883839183967750351119002975412593315305188176286108491792639162213522839665094828956131242031565639712352462139064863035475299922676877367632083793573514193693794164928983391919556694084176229315253734261025809830548128105467211113944531216312313126233649968823927362545060010499366498103575228455785433932346251057921622288259572983692589854059024924659978895562117175823641973347909045104812352942053839580097959516231472880524941998196663737218022277258152149300006337275842781249840495754024278489169114994605508083929709158247239547292006950448479280153989179369917007387121524424070185500699251293938790549839611047987722761342475182084981344893799362175072933752256617766121106667931507454278815184568474942523651701947685191317360506498288952161168388309913787920440020535413664574336106035042327998708172303245167660233088590274165772899025965083765423384762192384022664582153963106594223108096129946820259121137434094188777625300592174222996412000243430200955547519876385063200287737225432146685001910566322363290490724767180931953712132679018472240588555477792497465354209204242129329178853558372936034484052472471311643565552378138789186403638772352293312154583117990410338240281424569522078010647983790287796433524222254158472256458915720854607477438885481712344289123426304862346918504248360512581725403985628870829317049992203789073881769152376425083352913582062430478927282916440926713992460948465224871956428561473285556175925707453295625616425948552673897253385960361615973929210134736146842309914731364031511374853789342762824)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [71879655309419280076792281626956693839668407763871512934577304814559156838307621546527005993195534341032951687937477681665,40242836246231619959664590447878659,4823762012748654050936061688621853991533316428022591808491623657446779326106494616758297435651163761625287504518829922290856206858,45698025937474737275214958039581699276883874686934388770580719839139544464651140588245168319050767581271794229081411472695819,169927083291389162438055474437384219560803171473330039976754327988255811748402610988333458842012764192976525536580227943154950671,69691375926674459633988532281875,575864912923264636128639801651877455969637390298068418951729182126309949612494502104072873603772454664559551928972279946519062,4823762260674915400262791221853067589582909713013602383236003211788708230198936982752589539957206170821555024881835387794130838040,588838146411231290790068420144675773297459333547151850499661860246725275252519767726862418441100338775949563148238069738611226,4762839094513625028295218681354411255921650251143628267603361744454960226760591664926008766930230160767853558662851953671278797339,2464382518668588766438062212812398433922353744421404,313496019316770187182769683356824071942269429358235274196963738755609157022877869840898809061410249934068260859027036401104132428508799521,4333296491816156267204589899934207156777,546200026307791707756683833993388671472213484091181867301755422571981589701430523215145412359138410079721737708969592969339447,1655301149071541764606493035640075980241341581257777722,581550966646875081539933227021664726185194934840259371695091109530789254803525140292800825598605104352493199054353578170884679,2532096083573410015944112558154510596579412448562581976668147750364649915053140046518230680209896928994956681933909762683,2414410741082661363776036647796265696018439591797372,94163184653790370604685196675552810987536162465178965467536369204759724147898055324068266040196278039466241591910812765810653039775677784737,1403140792969489792136599663736115276748802812520347681039637666829955735517497071330638978725050373788555243168026739186331835015849,8690642723121028798509456431932888534575512531834880447779909662197004888002106299799555917795551880542382153818809002,39017179217502974132665604931828544655821309698858173692241865287522024180967179430274626630375333005631130825957884312394693865480881,4762839259949093522053906852029851642556312219098898155791243321230715842403220145297195633590738730019771213979145077214956069554,20048215946388263435656073983938476744838397737595675319,2439314167963033696482015632252418683577017,69691375927707477293315879183038,20743082436344684942875494983883850179613484945854512422883403673829183875213987992296769409615722700015256752084011934917314,71887843542439751766905850297742674822855953023097139872615539094549442982962011599032715462812947768843623272890539025091,4823762508560804469892802495747335588019326573250598769446760703550463044474299520224117806321195189257736519037156063511144669896,46359081906264985874166873347681219911584807809973514418183167137995284772211097333131202579734927232550030458294652396217036,71887704404105370748901131937382321190719703835267841041506992902138359240257005999507743906185235206485266674485448254164,4823787628687601257504375015553956700674942444288380017268836342480755670828817972316261401740139779790950917245123254723115328229,46359081906264985874166873347614470316712279369898669989865368634413950255887451934070357529490482866119385441106434831000300,362234426345247027546482342635132527353,11419370053895838861995490939502920824040465151,4823762012748644199532250182955240334792124852104874431057244720586103776457910943486065887431577505532344503522956040684152398595,766335836433808604888663175645287968881095190911394566,11010178381725551038460144660317675635588444486701069476615,71879655309419280076792281626956693839668407760252568393672149019617783919567316682302769080864676458936841467217481671435,4823762508560814322499067776915027567082308931053896686160183511030092069009295892393747271537448072354229825422243712198760309518,24309140885626566414948165253199162035877815055,4823762012667948890842034334325575088447087699162169388316191305205415948358932263025045511671748953733491341121391821604299842323,1631361387635002802742304345586505555779840617553240853,4823762508560787231214478122567629562769429244030523907556742508657280873645401918364720021076882814752896535093312816623311233816,2439314165528827616885910400875477365433114,8775340713298041517916674393938236484110109159059745904949685369970071048781075593117942046331077411497651900269044507,68470278517257658604151580860606607998383680585317675802154693906194838288042472227217336000577314627240995328523371651874,68478272202872535571884658888196953748436850762289657780188386168168185706266654191770867974370632294004930883419568710435,368942857983463331235946846056301940658651270569437266886627374619654727800647554306870770888759844210321976592186216374236980004,559173249695300336859744884149867885486302086361474726181609218572152017545695193655321998114743421750113968303891601325925157,374358228479793047758560936259706401016925561732280658635007217550542660042455416851870720900681991823793443801095207725465445158,575782280912390102730122882533768719552104984506132112889008558422788646578896239334928983658748575382561838146089168668828455,375035149791834262323887697535131958561709848127636082603554697916903651572681399669995714652172260275477377202208831644369003304,25122755452487657525002450315871453126387078208108701399479115592425157499959057709060353759959399347506479190426083822351804249283863337,24759336090339854079727788411927450859210257527765042369338370492834837855902358747397258234602517564726097929622950733385036948469556010,25440747394366985539617779481822455110166796303409403050852267554566687188508669300515562344646670907439312793628825275197725637496382251,68942299779345924254947866073696320052315823581743111729235146232516636510139133966838840934487848224277800339604414505772,2532094851809429191429186128675615243776934667130593667678557524324469018262678249749345882435021780274477896122992010029,70285922962787883192908894345996733980554310671632582372471764158058073580287234811416982001333634087508392285685843862318,68258453331945841859266988725593095156526359402339711983101029062593985105879637038271352354975733171884149128396324053807,371650543231628189497253891158004170837788416150858962760817296085098693921551485579370745894720918017057710196640712049851212592,20742931116633374850614170076401750807178546778624671663333897205175559944549322031386302999675079729346930190787135269872433,45698025937474737275214958039581699276883874686934388770580719839139544464651140588245168319050767581271794229081411472696114,315466074483539409221446965883702743893519759026257930885460202369299719428238880017310563398505940469406355919249059171983794996,45036969968684488676263042731615677831927998444044951979613869547446473189738474641480824158855496662854848034244605679608629,588838136294762742499188227534871048691076373398089755378586151853840137754700997547689064988623978125539160901227059267871542,560971746417288485359863176683067574211451721506612686545878720669626166847037761020272862065187195127834035420456557094216503,4626633635499628725104558699172953039986273447563612426004058621136806701620335547537817341859447056847577499617444614264827519800,310487140352159049153445205607365063102940874498947631373216828243940935680907437575854227725975859862735419947864309847912173509864956729,560908521613374739175121816842799531905086786934926762594165321006399983924210262812123331023309186134945491220736353989927738,560908521613374739175121816842599283120469201614702229309211925495655980375239326614940795872575853035653556169171701294277435,2532114553263814575856243313954557538898383579690365007346273351127183155235220435835704780647203906299163310040780219196,71879655309419280076792282060837218104332282489321434496239211245529083196036779333681043483988110756083292325560025457509,588838156498148184237066905704389634250596522259894259278879738974958084887160593459262770995726958528566379306771670666159027,4823762012748644199532250227752322562572181820234972694342104539981374053250827501213071799003925371023495648353763795728448201654,323718597402859579926906009540574675009234918452024851582741579945811205573080318855575284252762301041312336300354510897778413158717825994,4626100989410661734229561051896546815846107705279612207893187424851438099504906307043420538912412598521099561677917099517108397003,588838136321855079125816048017294258165735362670800926587285822382895952601018325251552879673887219755523887787258569553978322,11943056680354518917392465369037352395934935246255230572589881275147299811297631083177821808340563401963184588891795604278654761722966880098997336575760770018,2651891211198630822821632872308509513278627183118428447529266425071132920489607805124676356415376904233125097102298776136029561474282059572202,71887758581863890791310048821062458888188685819909337931496161331041790078124441808172334600801335673244272783598934926315,23238612482852622938003934053403299099729896429,97848548302725712732632394125042139502887532113601346505238533120819656401366193720078713439757022269833717865637911667446203884862953424593062953284120109753343]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 151007578062239221693250502485021172418690084138971630434421235716131733789567918063455396574057811546390127820498973795752783994403448625794404505857375608163151778569526515286229702420232545988280383902370434442407747160887373791794197013117640866517198121477473405238502655088611802981494442974515147480213311729329126042691628087473208847353491397358712017496570315532958516592688683222878523075852426854342276348107304513864582948722369637942292232379966263585914232132245803770777756990393426751307549923371651640175839166771983912785234371729641653579276925777195631415103128288530396712771789115012795955925994053271668446019495187711452637459828912982553869916706788192177914244154486394077060123035750215883726036108809278351336757989953419277259630828477588783808525184088752807519501679554598695400874698465011542445985106207030288286699050184337813099157461561266500368840359684009638051565132679589965860975611320937002065946075648979505229571966362446915731762055365104824586476783194232849595739087074629685848167847874865337483104042355190013117378337947381205493968139971288612442114458595414888988764538780527546302577085678515477308730918346767875061946729500398308921808435652678588076901498283966933637357366362966459130976398156892085531070792909908173708442601417445564463687756706067400141211887197775477638478955753344411020800174922377667288145310776732867378725949946812846093843579651344060101238220200874766413030736986275295126326703101138302049158509282300215765870312145178563451466887261984028584647027774737100515586634255904365803788225963008957858243385233120705898081529683252072847035754527711832063984919744389777485204242054038349313033071269832215061525610382228806842459765559677108220741065671448457235453383141215982686340252589601242801222096487126304666634608335507150780989878103441793640032746390049339680565761409114886028721142020971042454913780598066088266109271269890509425294630702945973801274556282109254408602780187139032146586611558277363367077539463369767142081821986988456734765188161511297006653747266693224238897744633884431329186154810994193071533683654595937518726893272146052468188734452513048754043498745220800538655337524855351190304797350897077786919176888263114182326063707988964388501567836391946554140516508996087923176420430513977661100691830297538338920712093824597573387784400104647399503448100882972551461526924164994426907239999272175173426567566563287785079804749740102524644337474713048399121593893473936188947322804595015825865796082238498340535041263516156116070101980174955699277463974538239937086569000182019117601528483027284120768465955218396096449890474033692073241112569040778290121325717465990629679365938079446827104417982195836621296878163253987211967942963604420264297042079605484655720567860964545619556728975753580661899881654849963931674086250479578310694468774813244114971219914384594986045325805927620805734775344550701671848609219565627623727252147135822204385149492900096620260136562846788417221729520184239160671523317255453896915127123311585201173131517949472007885865150806471215476)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [323717199973947152854136582020670932745187940293369417365098117607209351210816070413787291631855463232654755254936675816949217146391602256,2967432401262328458466435182585465026749538,367550689291269701597495466811256317060,27585275498158020602459598824318137,30506001939687760614737651921855686,71879655309419280101431661642391834613709620264912509971438923837877412101486582867001789631079996607808711235268639827178,4305889895783048427,29856964829951874786206165037917536,4823762012526696385651362783953135500775946971986610956365858268437435380218180354147384866531101539983330509472243994622102185368,40242836246231324685605836648916378,297767842768954025997260547760104416667,281816538684263403611384436740825818524,573443287033259053284879344666831180154644640932203676152025293321188873669976072532420260576023193691549,546200026307794864619936749973465582605348812311399395642974077281892500228316852486942891701546500871151434058305546055951775,2651902704496805410285833833715380866702819129505284707880049735804096399035040324516458938638986891402167448174041683598220887044754860254629,4823762508560814320394736926771817153749148543196325876240519202168410772357583380479457794268741491253826402572641192271161697706,71879655309419280076792282060837218104332282489321434496239211245529083196036779333681043483988110756083292325560025458101,21724292803138808794564255377683431509699670647285198478645218204293587058481593605100228450238673722870106857950999559339425087704929878279300543,21724292803138808794564255377683428503418371822548577896776116594546641250117852392244889170574806149341901603042065604493453647312525393991411140,2652190216109199529170639756064162820659454543804952008430414282820589949673743481846505384285389668635306058079526799765811029578610085307857,190366074904532709244760587317419008399210935592406,329669314667782341296265603702249006553,40242836246231619887554211526125019,40891863462119040783928672781084125,297767842154857184562405401256725063134,588838136294762742389082371088029235934563596371989040280921809785623713518626224005871846398136744116768671645130147521209828,71879655309419280076792281626956693839668407760252568393655693572162926254505964819933333923559515516590551857734678062569,27098388731364037204309181977306602,323718686124903201610901316050673633438052982248092716874403334560806924006265302897626658804303965572175624843904727962778583113996019186,11317830366719516237482225981414295369989363328902621349068100707828,4823762012748644199532250182955239867536803151176779664566164459113207741650068681025283828900548578166796047591462268779431568889,71879655309419280076792281626956693839668407760252568393655693572162926254505964819933333923559515516590551857734678062586,36666525321060801161865302475847800520684031720111790006286636369150322175]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 27109646437538458795125905790553151024742470089054817759262038240169074009798644675056544913034949254448389205366291420299069068993198112226377510555251401112951727010936448235524846505999665174390637683723900549524907121918766867222261296516704145804386522436956676971712406594968214094530305634370318730318952532451203888483795316951301034852215415128679218582390371858110199053250966046158703025071036824171911151524944072658396694304911670412273115609627121297179906424882771285889935984410595487854491494877878610304116174557884113994092152230568611707116372044260936553437524711765767926163581753295318312397944556887182035732131354103625901032011008705679211228898750564499744826271206274144556503623809216510747507480931166244144024460938644775090689662213000599738028811533136158473482081446694161770598940107649985165223713235260947963650593821454731451375092915131749429193437372728050751373883251798509069798330686090768247835470400080357195399872565207893712778613319526421204962494752659136678324871990506311851811800179545546166752123307161084011688721683127194469430871699026211428549325833370449579213627421159170731471875828245280402636798040287900904622317611252180843472612543872293387519168863503472368431806301909177826598267769902624061737143891995527658829112445603966078623356142834163371561318452764475296915693322011774854320999736622395477823355388057157415509343963088390574273737480834838112435819834543828935078625750536979844044419859369057664030854193885611291635322169746383518644345809916895811897121277225255997753512357793173010702729866265408345710959119484050168249240933806837891907290054435417155863283586574499060045255783696361344301418410052329774648959156255471719229785144402009160810143096743787919991344930077437118253087940893793280666401897317450260951822302696519669117492627615254334788875207114007027116525960284227009911292428045823919185753678297526574003935692443998944587873849033333386941409788122804409483979175878992916947294750982354821875407375297680913413012591277379389547676445806527625597005980234813639887810493261449306472572108723910606304307927212344835661114881510909670386255944004984768916197756501507939899676997031445505056290221202259684176129484085471787836446639625118775864197931294495287232731328516677690014254576590579523709985001761413901892518825711570850549435496054654551873005931500468585887707673773917568052247958902385770707696754366169917103116556591675868233089592444079351576714807327261631765528816247791453407319969782579408287221174536307597962012147561428685304967175587263053914006966140963090048021279525226459550015306261484522652680603722050251564757191828641590345979532919897573982121536254422971209176780335843661650359213177633441933558705624632186969745926910533471309711480153476501942396632512796209941145993662412292087008690884078871775890)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [372869224530801772816325646665943885338,21724387327379267852446302578325736421435979741538452621472703058220337657723981611489286230083180826738835835447320413768961197736511009953261115,177985338371043454705415664708255608199112128380585291847262871470378669012758739939949902393874220761069864142765566581097440238879494605546362873465,11010205320123730321662732990636512262117062784849701611178,588840859790985999299484894528493229587280406528665150730456590481800626584475931957535810081175727607613527526091614826112988,4823762012526696385651362783953135500775947469309788081507878367338120637068087582120361721107563870723374570366952790757679933410,39017177863495267659429760601628513681143152054983449444697163804956572669950870987101971300705032331306601343582446367550642598291427,175718518980708646879903477395796027290951063450885174857649278742151550922255482283785695443387518212233645080659334408597297130780182903589311719396,21726817782992517129593885172239079749985975079040605091357274827095475312478285379253127938747997561209683807771753720208217274428706772930897919]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 423983929193056489630709237137282688334704391971499335379644423302588391167257306346034345358156750168028903373938921805356296419794708186622711643689550410598517435314585322054447998539216913513546520094586260851969472411843263401051039031410683124577485769048396245090255867298970566531709288996230783809314175309962420018218742610527230071455970229597286039698075158802965488790430767147516077440376240589613747413503613605574952609293035469762088374852619534288675738459599451393543282064225946438343630714960757532911003453417529144217716421953131575256225100898842433792474142589597450787407647515603943731420357134972163360777113071697796972329701368391157837060344282320024121801584241674085228240996865892583467762656286507657455700996244809169000055781299008256136340934066594079284532514909266324314395327418182580726012318762460358305719963562226319963383520166952006689499022293169935572578519444254873911104164175391397555985162109262064982196025773294253893478671391645931873767973094133005079648402882440407025598358881338574352470136662625499223138986617004143710971858383895305573304001161132908650360442552756082383422781020162704337220570401118069675040039862861934730719164172643392686611367963548971421276913700643529492896673545055152519847563849604416355693348954552007730696285305239289298509906085601996907379901983798641198520560568199461070860201975485337091801331972278179699385776765652760568760422525958775054871326851975396841633926073347251273455957683286017868546759510878278400087424121740092539484420432095629338853266314475948747753158625655895195441396818017706568748433150148079238564701033095670837141355440616732910132287911358239023437822075818827274870054429571313160722250937960937497450419527645488738028658099602718555615713680494710769267441544307048892299536536531805744740886572050072099649166362995909468223137213575552638272867724175835772402384261050830677475672978363980737756093563186447695609933814179267085876644047037764136829097513291487189737464161583725151890174528266172425229418978111552906538362811094824830823318715936578897885014204686789464628779677177041790360514983578664747561145786249362191381669946550229869132371839850045574508826825563607401049778524544581054574655667765811136487991997831893817323838832811040042994858627375989105112133062618369854393309440080376472541064172702925204432193407743397805070045785905802344339031756444389678323618974066841466336946006756648666626049823521982928537325397365953790546427565422072933735342796654558512792086844169901123915824397423946723264936704467808661594095325627254399414876977389293684130114872078785647256307345328713708163343673867523921565395606758521640432950795372224855470502861149972500086593945789159605003920347651904325181455694815741682420781)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [71879655309419280076792281626956693839668407769299267117576501475039046760589867227149036524397435780382525938308405635324,11419370053895514313744571082108340899330140465,11419370047913906846519495782843587070566607156,71879655312576143363301972579967083453528532180523865222589458674650573302372188202130526114461824289622142554529171876180,588838136294763494344775324018848734282608045940042164160994431742146200478958586254467036019551924099170463070550465735403925,71879655309419353520264310230813856686667577298515946798978323189689166123129312460099326916755786192972940678549894965749,71879656544339757176522023943441866857600016298521848474025064463210542051585177694240362542302674962465631920718428088827,1458062059754675672691451850007345381592423842850617986873080420819434461797422960771561621659952597265096669202292124589998602342682813909686084087949823]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 491430588520447395427984805303348054421806161905828495076727678622159146438150195841881240016451719574379560126022978561264503302914778677455526925833872907334438438523326291911579990788155410331760039222548889880662963500370603080234277595620812331303842337223191129651510716914077208608159109541305535285830041947171771196559806241952253437067368964873020699413113784357756055316727105978170848559659378731213951237842988221761974491537429784021507202209297214090191808240686627753595891046478440017392277611519116706653708240908360127091996338737466176202065516593636671198693606958509874802232230853142024961997711418005855329034195150231119548813059485033611427095448714659724660892237051580032570227591989517113011305997052540173808092527841923956564666079820696524935203012438775091348925312347687869502206430992752365008821176631982280614395732574785508617628365390820509650772821859114031451903430189797234301837718952576629717504990570071252940384945721977970663922549314002420935289052650613258849579856996828858068014185178601531821794517846184449245547160176844117355220751397515499786917815725061144940520258434618004029540115908752224680566584508772016099685799464408119460425547312871034021283195534550075274158540393823133332377857986400936023025530001999160011835981581169739733396402996463378029807171407812720244287762305687968644258513964885623433860349063548226770307284212748094033931763321766292958648905771119718458498365586863634021897038789829336891448700846032567022568623318556689461870354916832324324235115903355945686910121121921864570296000080425911005645668436877978786617628634454217429292482525734012014712401959628408891193240673643589223601541103309660254672158288859126204798879126330270379601954665997185192126422904700527176346631461736441116140161157827244336505375988355188702119037052434273464616943789104959927123585066352541699621433334114488758015484570981034666593729520745850397405514899869598850939449854969937296585469109423325611163634318703871078515951754495327555390097125171140044997371143768427443708721186335332581422258028509880912134975417282553009540442862839296355081016004054600411050633263145139788191040852387792494527932808442613723122401895372071690472955664069842611435823267339639144449617706179682961625344023550322902383192643733774801824775829348322346397415367929839016301210574077173917775117427794289730430202489925495401919389261256243806338361516071695077893339574782616919854368711794900408379084235360954337958053390218153266363675656832377664037064175321593669397228929771323118378134133629261785131641500118124715696155163102608912822754825964914948514597281700596452075748943903468968582098664043368694322308099184833650748223063188095188799861638818924817793692011741309212602700106004472365577839021011363933751300)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [8774371986013095712499057815790612040975147431671456102741173531758169708801997658683268301215761171386743408444942859,8153971047084771899872651788,4671454717539370922333728940781572114995717381280002301418921457550150958949981367134948204918614969394610633103198413975147620886,570245937173771770713900591828994262093542095286306257677499624762365498077292131813643024021315959871963261745379598043032096,4671454965465642123064269934882317142006445274058631980361606176700978644623162456208959567509788808758519858935736079198053313065,38268561107775824225863398521250338456966628181945184119335617603355472292829139362953728538211624753603123931962690092146864743885355,69610099752657686854724193338500276134465587803504181831912987540060687284772721318766365570546918430779176842406622505516,69610099754912287734187073237274177507383351349784837078864974615939686617443641982876389676272069469228554797317280082477,310497809568895749407014343521038486444928716426372396640724046890253202812689594968355867937190020231174388039260185488090051821162310466,1341088528850285844797767826942162840190620321143073606,297767842768886324380366606657610853192,329669314529127011824483075406943398729,570245937198398024586647141336668662156131853914496473689676184632984936273260455672887764790941512332856379129060954241870671,831031229252002035786347782638522589543787715459425200189203721041,362233777308130038105880238570134940499,38803199170247925010986973952662101699308378,4762839094584244505213400324050093749261135772473713839052705643290798928998519942449780001936368986158991513873701407894030887772,11010178380629424810461967471664912011051232221959120071517,297767842154857184562405385863562275678,93546453385864157850160269149009351804528731892575,297767842154857184857697454617018772320,35981706056431666090245471240706087855434593,294727530658701816853314156427919849426086112099,2439314162932590055935668003170852045597541,290802512384164065991721669342482283170977917798,40891873363220765341764092290706280,68470278517257658579512201078803206871421022585193315373559470569842960411656471511361439120152329483580524854162061634411,588838166586293383821141506573860789744007533326855758457602391443038031076192401890663190019266578953041730217437631397079916,8690642722845757444172964855577806861639352985721717028571783408274147550037566086134012985424130725650029323965541230,364227619351339521777240319004015733616,10727094632424679372847656953733940124956794188008450869160593959799,93547479535968531620731754838656181510778814212987,1213429280777252449157514503756341217110616035055493106647818028728496028423405560943797573596139771156933924089908611062406607642006727669427069,1502724033092785000144879726886449908735109491718204342,20743132870912616327808886701322184900522498222454594340936471631238641703684569297460875072980209028512923470359609055751103,22132243023795657009247597074437701141919402324119473266639664692951597651940784260696176530083306333018984902684583410818154972048048279389998678830922927243335966345520817789812250247542813239313659902868275840023146921099860312697855]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 9549989779685527579751168300022198651685350361572644649938505775470258292045584871286865833820380604009061986923636474329357466960003812663381367638768648290287556640774843732933809794642033688314815984749755592220690071323694992925071619401510137391965842928125111614867775472413295245917532691537733154600050104028365633361712299139091305263791116552842045210297671327994167786670334438513716383542125484885495502494026791818614001900865182794016431621308136582490022421129852075436241967125202436465220688645717964168773546171066910399857530742225983700050855242744067861131698407710265266382850665768540959590910980546951137788370223981231710087803981252347257176077361414420872200758914770492585103978543286326031285273504529428666932413145591476306330820068322512736901352054576803351607733280557290711966121964261252706955222514977959357811762096381016378543930073687482656089221360228534554987875386217380040928979598515037419317516497201441473160812858913206557376340754304067207078346791364028801491668554571103559786598523067391309627451798355163914987783570505216062496720714339977116708438952134316021428314141138765146586186564624236687159889035134184294732790659761395317809695878937879278536190377320104709874953841461153714284816169188732114880815935423139802768371767868491896860844471745958448921392796241138543554362685364467241405851970137605104637348582551382033858733583798387378276436456436157464421256484484338632428304523830488521824893037245489136806112018152652286432447737873297331086672489420233522382101247315230855364841739674360081495950449926925688357655984483348265071758065552053033057336984177464661107139226756726053558204689076583632664233422139971020634391953998425738262997808259920375908117645628694471185929854071250437681323731478671438078169147403780072508447033070877476303166127799201099042921868801735753292077828419865579200001065688072510207826232344282516548596796777289681588544507384624899494970696862247131880443231731984477707731225875908016086630095234560595311724837202445660214006470313749753786191162956821278968347949068812960741069259105790123007989739588242254980410282438777680687696870723420614942129549269923536362883430013360045925559492967607789451161711174299388557715824566770188986384186729565438910913167148798241706150926675682841171643395228511566063377319439321925651896187187736321624399433795073428958323496186587963634870264920254001194475588791018302541733275245498435140403805844963902402002107998110744550673516707214145374616946801931323213622139461808090566614317710010109665694839075272013003406609314572796246209746014037950721746254480982103402118052822749036753478662113168343938707095113470812296792072475281417539316614860661769678007921346657441710281761722327729554802399934083823148539854756994192651202326026278055244750635084820672058763591561670166962090093094285707619497333877863418056464826250889065396793062195704)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [780530928622219459464194653512122878138779241409499294382136960012204554882140728761170579955952248695607005260265336198843762032722001596099727,93547479394391790254629210224725072066177730096287,401163023587577999627298268687342927153549457095291154593326441858005271009918953041200,24665936467936823974012618985051144245982178629,91526267701780172167351915852811645498298862842665763659990590021545292,20743132854902093833820120404381378458476928740520622127295170932733144776302184467892678458581989827192145949522835252817356,20743132854902093833829082117680502191167406705330382373917446286582301010043703012507500190698459468875366829514840671890893,38803245693227757678422257218138090881068494,38803245693227757678422256947869334532697551,37131762471410299957428462929255113485369437928185811769129466132326580968624267388373829094017882749721975407306056045352435637661169,421297581470209699232458866327073547071797360351678544846167387638,1959820630241826137192559780751441469918068195360650195441750765519671156243231341746784864093442420164705410178829841428209568826671001639643650515646943623827251147661318796700878896581684735]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 628882192155616614071816850138408350810875336494639186505166549397693734381183434847423484612353461875566066651087994927752663722659451845539115841976200419637130157226694595119979557336894769929399509086694604405683794885184999230209455691995717991979904788857892196991737736466916988284744444064743602295318134739713449405715072674315157819017094753587263420093552388050770266126044299367077208457279179875542989326920137294855959992182088567178131596571913992534033780042664290548476001556529940079079061751660168151881246658471199574931881542698052643032232586010373823285986449638765161098000991676112447331043536219329471381518422898411619424914207265532360693669105126957098184696707951685686285021009589153162345666132953288228919283702271083165097558981642360927251264207463549594146225554417589293611840475587251432068125108338965311093151575529731985530970017020172740741248263123047052036774741808002839837780151722670874077734210287207100706203067997435754323968044973569504441317082265817974378220387397846953539165288732276866107072782089926711167118803855424320325867527316576137575641033688658850982760476568685947977783458825093107740250435850003559854428553625357722166556683826638664598769274012530423220565436047577300363190529625238039465594740545742286295312033442201166759973866154550676877133596386841631991444210277302398075591862958852780165974899023285676640994805939364086908420845170453654924525075355534295691445208084087711623436946851866260503058953628693847755716157315352490346031764396764521241929723244142308257901758167105155247112543266745434580922512607485904649154657045299302370909594346112026390855032278930231425819642964969542950545023915167846632027533399822894396509084755024175934543837087074954929341538483313284808083075938360466809645940098628931282471674619081933890841509949279593940677241071934898709431002492210652773595124191266869921492611123611481391918318771580441626118961653597205117321641796602485574222751629496672553311180230156822195226306767165742898680540860115123077957255938687105474102077402460292726961408199317702294167392574878220134163176170580459528533336404390560774024835787069150725223138130795504865895966677230145706386240172766466592246409556080696326844479787941856566017958994917916998718280695119646932415573321856591996975600773231428073697298269508723488894633871084659836700058131056625164779191604083585860024889427201005945769361470113995608920692786857174468459876583504273824910321456015905626402334506422745805622958094635466999165040058793813790945588468803674613481397254659334554280473380331775288620162300153886555040485062236194448237710139131126160931446435437173159631201992436425251053153016851698586853500393417570653046389256937694654980569380300581782952944841355931586713665344334220384274848)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [36348613544293942338454814940213048,2439312173633945272344174482106995913535319,69691372300930018442830211559353,169927744347357952686654408434186868094837571003801890858386376594338043185617445161563188639892922780321729135393638149980794810,8589247504806682855256207291,587020242497058107142950653047585652937931220646767996013064366538395030204951833218015311056588133447042831185649934612410300,170604913767240972556177661525457565112311904610071795935896550841471763798005277816618525007437984051839597771412740353380429757,69691377136633296910143003406270,69691375925493147428529279971263,38313243082525698025324901408893797280100288,38313243082525698008399644209923057177964481,38313243082525767351176026633343068502339522,171958839053606102250780100489039548206887493432063496256371735510352393100431616992122340260792419873932986015895238817075015619,173989520256838653435735814070434662798573487090945526632408009303348218469453839508664966108648304916248926841712567879530033092,4565710882679937472811141152749768923218627914912648892257110329541079186034072669029148661787597776857837311811305138200040812485,20991069220407744290373170544525450084859710851173415333700054079922000490350023283779625974242963510418526708193484859355078,309093609473006916969317035642577411637459628149825058270359737108970938866240432274171805858012235413403930961489911,570911791224741243513593725497487353,4762839094443011704483028521784801678190529354360530693964312139669365977782598334672519422559128176193075431279570102886439432188,171958839053580241226737013100752487095170751475093473339557731864849253453097311144672475439428569078657206303526131066749431805,20743001725025472232993299752418373393786358623802741518838676141785691183294425953259747896242806518902007020204289029156863]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 207111153079872553492471832932537589870922649849413212733714609425181036963914574011810106195421405213733989627710133778777842988372087456902818446769039856981899673400306926387515700648598455338198062741858950730105142002503415740492751497105176257352515099784182953293441141752747533518551002181118098654565007490302310546833145411365405914218335106800438928379978518318628797098047759479610208397988893479324698744542076407928381964804770460630307866308407274488264721090242110838934136624580732244181950219827646498171364927372221325252171223346172445785386920440021048165078579405106476198268701969566244364261845808846573337529686535655756674058744459674188598846828246028340580707536704957168139962346613637254553669481786269798517511346281965335981313681348986469809916316864655979191432926695541895168220186380017600067392828048312340015915923728889904531096473194833725595695294709351212622062137969267125410113859748267167620261452683294731498990812168120173297610652599069266354273537651612525455520912835936281433291528138152615711430755832486114350612973056825682877840021894984054071758090982910669661905399009093143087483998794363173376940631605318203641619922001391841465312252664232222483911063398301049475969855946611890397551243263712941990120380710353300463662936768471624415386404827312335043481166665505569115322183524242526076443816135110728443105748336351805872224939544608483730402740354159607017575129969616428601110981050340203068419351198420908568650388257016452183683221344532176802028641893456158919798941564318296741062677379363293572342136338653833460541616744058625579564381876820775630501344912151038545225341727669224502278155592917726663424504427796206975132233648864685655253859764534680935222568748230554463738784457187053808244021255586357122524189105126613533548635193018280041897602401592388383084331131104686781368947921543579335028300563381172430272705972374993248279726618973790915468572425014483515491244063161126908367943929838978115759739362621739414459687710272354504981410659045437444344032083691413752249753927435826977667018878209310492927231840525344243695831338323656828440375620920806254854839833168737096500397860719320284298770189288938178116038921836501077526248448334638316747685630933902247372667442625254361428442898049765267051300305383436885994421698983120037085446547948927585810733612547403528053179921548166141436118128986568751888126812865131166208694002565913602293467001358906457570591112564429094177997978779904513106412618797823025896441167752155276227368301435643729524013348556809636483967388488531234149915243793150047526685618651170537143088970367718625902444718080468272358060684896445538154281417760495622509230467641331280620747656087191204987984422418630394310710842165005621110417758493908558197847764378850204931609078892011099787409370)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [32453598578868994207128212440461524,36348613544293647046386061483716950,44866680884210063057158141417632092,5729405029846300501872826538206384201671951910143198759735859948990818,69610099752657686854724193338500276134465587803504181831912987540060687284772721318766365570546918430779176842406622507363,66654634071727800977410382677356849500204393695074686441912406280412709581831262715176240213196777663431956527216093933924,40891843652658051479112226904387951,5497676998130430746614140791558894957911042458110203990774905511493923101561959882401641866354302150505702576485872808306,70294111195807987871727587683772065931668087729085353485790366522934512028748492424222231221335362701004276783938608935283,20742921001393132861935270612436643120128783696692423768504690286956907918524428947355471554299521944868395251321435546825081,570245967464067641975618888535439104248833651618485349165221644075945368197671145289329743475649586566703227379233849444774268,69610099753709833931806870624594763441827210791768487613823914842137553640019150962017710153218655582055553221364929376637,575864912933115137677738421454947215994673293719692864053595699392817385498769102112401873079679092254060904431273652787458441,575864912923264636128639801651877455969637390268415692230402005463616338961144628675286741052783923155087209422071501219279247,4717485366536225698895061263711322966244813510653296210501056949219318496692865245616785974146065723281781443847750383862345216402,3039016589670109733454603984927038348512655284936219414879778321054279238943090061911791518362560965963421204706926370878544756715954,368942858124720762128735116417034800548040746580465021231202274077905052084931055240281699788199415875005416253368246051761402294,581401256645875452207400942600683798607242352827210505269676637576832535835655672784950982111058314453093519958935677958205879,167102995180232298413995388809860454779069322143175663124599199639473384470663184262448485778475484209986095529869955927895682481494157275577,69610099752657686854724193338500276134465587803504181831912987540060687284772721318766365570546918430779176842406622507450,570245957375920638710840717362048929634324306340686825462301430018204718809173200121398036432825386021397116966203960187793851,11403541417535369738367343430313634953341262296049673147131465064639096515934652483424269663496975272368244717128126348382897064202318268,1392033864445235563765544852333207391932172944440568680759776598133656318693423745145127038276111776500505779406222516611458965549501,11403541417535369738367343430313634953341162110537830083476353447626019930092833303661628317711684180963000286662828348736243316170011070,11403541417535369738367343430313634953340828362563467441468669023434658366459823958069552695823032808089031988672212358508095018161516991,68014217537519886867616993260857518595823386950515455386147041889368019483460456512370599666945366130352558372677979582912,581483888667832250768829701573225769833214733524889254417515214152649834724277748551915981368416672175265429733486351333044673,169926008843412544404973736857080980460470330131868306688005514247953488733216799365539716937508035979117385747682870656623555010,71666098902067992736518946929819091600264415520417777955129993086343699122262468172014328825897019184846073772218089845187,553554273960583223438389803329019033975802437632777816342984335498657860932128209307045250694836516340487608907918796598129092,4565710717415919414224966693294462092866443295613441280630245753911826719103512444566428449003762664743966132821384621626354676165,546263715109730422774570264877081006126818807375162542836746058726944403781678820109483350917785017109834296892841848595395014,3022379892600531609484876489503510077981898013541045998265365741244310057812483802201527936888808434204401829918310211996693173481927,564709593433918668875967174854642342944864975581300581393118152232575166047299301176607957752176037260712544704601171951727048,45780657933573518350083945539107875607874511999319433874083884156353712596409578586989619049022920927301732080385362432733641,374358228550433464057941387984656881836982259000050519509855256003106085406615161262998378154976070725626386765404939606399496651,368942858054103747535327297781252421478707967837207127761475413072218153164807298717998428143053923112154919556495948255171031501,379096677734721966015228716912635784650472263767538487289687618567633026118197040989873334415407949887413920573200307038724403663,368943106131682346899944400621809768178935944316435680016395764791592788492889567581093069774878159810186612281677860732145873361,379096925812300565379845819753193131350700240246767039544607970287007661446279309852967976047232186585445613298382219515699245523,373681555315970848857231729549788670992425949083923647796228127356119729204471447307968026035310038971974146089473228164470780373,3111105322812397684991385743396088756491863999953072128670821087823977939662263822138807117884140900703518348669075126295220346532310,68034393827317828115628630896828798385067450594505638098931448162359331058365073802779306984659508137467878916623266066903,20742921001395988836540150969812348520654103046961718943133308006406221961726399327251899798600991275147564837046831951229400,68934276542226399966715998821390758420511087090306735324349678191063607725704357194678329849779519244955264411686066565593,568345401262266238697397044963117551449533026127828926554138861065797883846151786789679079812155098392332450674797134926164442,45367497953079612975738998471587393707981759072466758112030978659307208976886883995848875792498098874271987572869722833793499,581483898758439775126728362342811195479368331426942140801555432877971881703347725696729351419155517936444254784940363986612700,5578372306820646640040888265683989078983845764136117225550863616385818339749986169733818283644306457738074550610021167581,4763516511789136373579106074639139462503322018106241873104975833200615539094119848235890476083454745487392608644618461831747449310,5497676998130430746614140858308489830439482532954632308573409092828439425207358943246692110798668581150719764703438025183,4763516511789119134900396369054754941283627754843891174356016756051152627455289447551595577194248922553026462394200287840894562784,4763516511789146224080269840854264036293550119967417306180852567306001785357538110841436236741214150624430167566953736385725575649,67572543208079006789779015210964935901448743805779391065272159989272503763200679780646873358226016709280857116392221159906,10614719504837858353766868457931407382220316428997015205767751213397342605838388708104239232930479892500399794958373904671030240392800814202966094307,4763516511789136373578720742234460966533525084063966036246034950944334798284187049410993362438561297057866446338043534728727998948,20742921001393132861935270612436643121124037386945969927590893802411279373050425393251109953167403374835860151134129565577701,557336402586967086807014846286629921043944585814814253259763926047790700784887035152055270192650248131031449694260989846991335,11403541417535369738367343430313634953888141665720764385832720375918622807321371064085977032933250281662328512886673588206484316718477800,169926008843412544404973736857080980440094996043319159614988183463986805072691175849173774518966436106128732240308357697793798633,169926008843412544404973736857080980440090520134191471535208785030335501914415095912436475119738873950267637267369564350808437226,5659067615510862533467635739809083200056649070162030460326821721277713577938012457065994700934310764970446524734169526764,5659067615510862533467635806558678072585089145006458778125325302612229901583411517911044945378677195615463712951734743533,38268557045338848717782463719070710950212492947479240452080316859171829110666629091308523156230882942987126985542808674430189998027246,4565178071326952421696540005858075086961977161934903422718324171122333549112517328556122118804195164522117015641782474972512498159,1661662093611707943582418093166228608241617321121723596563681107702881431157141734262580776639217856747707525976271376550834497054683328923415024,1392033864445235563765544852333207391898798147004000948351624026009757740824001047863339195507925962422742508935053530385722405663217,1392033864445235563765544852333207391932189241723207954676686192110290588063975835841622229702996723030699612946287680682442124014066,1392033864445235563765544852333207391765221540939175095771348340655868718006659739203016154134959354387656454211880923772258955145715,557335938588942118065627642488687084707777910430084606554859756784872931446267112421051786257035427961880348702754275927896564,2308635767907907558851739279826076329849333,4671454717377972913620025559356276363475859295901317619247538126778927343640159024731500591837194876734569476818309885560321323510,4671454717458675613643513002557742413090566292077100732108148403378922577265169571219916006014090686613455181040018684806703460855,169926008843412544404973736857080980440096488073751615053973885993978835322424758981747311607794590184898859200748683900812898808,4671455213351531192694281208776585140442862134295628376523577621119239950173453386145994212235884787628851503786590681757844091389,4671454717458675613643513047354824640870623260207198995393008222774192854058086128946921917586438552104606325870826439850999263742,2967419107278430314271948121839390065537535]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 810890792400575260737226501486823103464601760898579741324224181116178471014289097559792795310385459647990975150854994003560312245672105788393180925660370014503802602188760738354476835647759885853204847239872465874448649179216891649771069406848712888274940212308289533023911898661913591973446059333340820196698188891166024457102788502296726222286380232008472439513351912896677178000962465491543590171317204546861486283314136935642512558374517709837079877643782748456229663343125836957916919010292540121655986616928617982541298415155226068504838538013991853145528310433602114303670626452796584051128860148990678531561468334713299411093584294790522675170298056066637376028870695894984702610569165856507575580297301610338629533324784879408930352510281236021648929089302867382438799053906578567948308788377072891786396759258464867696414072144158401558402283992826528900269740919169653430341052397768189867569854894502247314454010817197409736043228046072263144263758043781600612125323106911412060926886141498123872930271342355122394002477264107978983825997870927323382284756207812403334257810864664415429173641915414104005071309344613643884891112690884652952037471723051913004968043399591529643845336714941076072031450005321176997778073905236597313950676305098175512728988576665099065243598813547597537010214091989175047891977714737090648504920872764324192326072833570420754276116564692747556746599504689115152433706970392035240329157651790577528748185183671401767550153931891277214126042724122789512251919708617843086679628328740790566187753505883575672589904566501097715201674718253330045533992349189966183175329398544803576630258010877710552573841149812667827302104567335660186389919051724739839314322877695000053962793949255737441576228567742403308461009180638612305150388799849942987825550644773018638164660570078092702758676892776203170053214493247867464206079876700234242568830179867679292257475003312212483730792975976977577328069202284931236992037691711395216273366453713501259969664749973650949770179802401625448411153398478545105236300709443719836697905291939984255952620879207119304368584730722058256477454624197421325514933889230700362147166780109386215517586109687043676725652496360341327856015647363995911825928162954660749632663519293320487363877854980425533432520036011347751584211520000992651312886866068730913998590610026186884361500953312118370011900707745802325576508473358167574929368588806698832960124362917820966171889119438348216099835794243435597807331635674707187179862162545794722804852233187879133456438825940974663098283846669779634828723496845639331749842548965758611962893052018751661840073518360690018641756764148621542353856280964792446083706483397281790951255446205372334205721013237684560790439365201948466188582158295567815736667897072500024627091084239541792052778255079146820312675891592978947892400003798250621764561564204499990549917504123161591882631433285150473174562028952882572198018099425241069486018795433938783448465554672213609349017381151341046781569289661718163034883611752574928984877027928015536653208518584456659493119382719024748434277817935509421869511113076680193464121394453398907744286718892384683852974)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [11374746790744855695925544814068252799131464192,4474988635739087178220910505349439917894542847223204268471551126209864064245940025914392771974983985006072686375041673975663014416,24264604741408547612135159996686886344465265256,329669314529127012266898633420898022107,1661635671570402349680732844147164263500784497550979891177553754971160816557740236021272022942142310014572261137085945562734257204844925523440349,780530556389898965585900723726857906570399586211514759783921001162340558561835816887495192712057865468035694509015351394728118417151174385971936,20743052159596410174454310197612938448360155983591852495744384583270679419158308828635456027751048252145357757925040626709217,1425322150522446195777795372585776890524034406039554455551335292871889024954302135678113816162789962549177430180804060098369194930917,173989520115619397445827666792436831063168841914021383301721027616313183485607863774704992738782257346480220318949632891557098215,8136552010708960080250290854169537292505419152230796684803760532276942087625886561910999866214811599451186117851853544,8244907527749044898084058214444932230469388435224576663140618339138617822497503891092389098415745117463404344825197289,86955782180582408782536549927066135928922793311651785842585043864262939315275746599656610941056370760298198289395696063284517142574854482977945429324523,1686068988954568039342787067846604770368948058323270602805604315706103680613368769811603654951339714742841033398986819795034869666948076061962988,1344011896296258296781063657258440197182714910965084909,69610099752506958074165008917188421684495814778273758665593390805861266727402612443537635293068357110429478955385763246861,8301547911656361961951709334588888675314190560425870742725794010907221047544031131346297106157142183697063872561263392,570245997723573480329506072948183028931095720965972067988460220565106604177970267193461218260766027800909163475531967819264803,69610099754611674283592022584104323990994316210280749712604709672489153373087519227661719795508715997435304403329192407933,204987023728016030660447756858348229206864118952846,38272967214211839462075280255389390712203063359838259026589001196818489035194884621660620673124856654799713590624228095001359244440471,4718034869552396842762742888193760137152131278946746656067585223102667288840261842839656806525837719391982361384517622056613950369,69610099752506958098804388932623562458537027282933700243365102137792858527448343535784327894798625466898249463026967229377,570245937172537000910537454487337372496314431963559415835300849003032187273032353577651706269203686461388643847982786958963698,2568159617429996862399121588931736510311252979632703095190978741136631336477036508528702552396706282582238093793009187283267114899002093581311]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 957356457837046653053370218288287619556069356000130384965208803624610540967813854678162581395940231969305091842763167029564194137495572404796103538559511381522211441970176110055268969789037951972851595673206481747671719946034716430616654457068613868966690988300424288538708807556225214241567989639977702693676026906939353100611876989541341238993504000574274840414282328307158562538468887784352894192677352583553597978378526517905724246739540476856708655829027556580410022558295419758672775355805728461884117485250805618242014308346388226450887477091702313772733880324214124888367426299570074585630478258581132085777337192293528082648020844765199568750573016608138377752197105787206133697572891532942725928579018903616700406436824980220045806710043879292712860191757044345177007431593066836570867134692848992109193731109077019757300295017396943416941052478682594092826045639159147197855616212481161557154773116847634380350225799736289733409214402892007939202407574237572112981112698855023018371784737685315939539061243455180924478534400704065534922162255400112503706138414364591334489792703777853900771976014684521879184677071852510111027498647883756008171409760784668679661863500724528389724429646475217312002975222674569588314540995639767957268209867222601942472092623376436594465564313467688346512026183643763700800767432143001169362006302353835342895771602742350778162603043180994155818185557804483388502210555650336435825039396942304458252088694331455861261559299556746147708258019096680378447303292316599589559015712805669723103998211904919330224038038784382589005166115167394384293026158067910061626099882569876730290524262562775021838728318196455474904410257647126185367929752567335748974625772020605317010681862751369975735610697800151644755016275081304839637001465897706012456884165788780511884569122933943502966882129130500163831761349922571483646142739143502952202803051101524063663066734190272219585572541103738188787609603417468190160972695962109284566833228765797491891631642419470874076179403024053255732797149070850853777495614708286261247124407663834597288200626534601243674706250662948804604399495101017996537498343129971663772325522599664273327217478549858252618456000189524517576224219761085495165850830157564103735821891363541293883291376000977876392050623061125462705686968240189805721321534976818545325474169087836474588454438596147018122002900262621093246715948411777178890992533179216785964850728112206215160046735269992013742537358654557644029844020037573827325745131825155808653868169873932246335154203940299780584311341555924595451887551434514793414917925748542297975247994371287133145746590248872017873325021282400742682810220965912496949109392581568287651927340030376393789173089009768905122498518362282217791083085868625775136675523857519750380689330742869032592959902899525423183991305678535525379719260322407796950593571656731681059332728482163061305661621779572043164186788374673897779353555645222422651492469474339060887322904145390)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [70981920001443504120061577684721363500064866994209012605015202625299772689215597846664709247148728805005876781475451483206,309093609473006916969483909629758732737646739220619554529313073399780052363892544899782916774088847956374474874533218,2532094848803221293522967647682171450275159063349819206918869414018883680334005440074734049255179657751832224968120317284,8332330728997295148836302334667125873599409106730921872935128615129288017678013327136464501668771024041444050678691173,309093609473006916969050029105494068862917670354516987467087162100503582901241166625379793339791701505516132330747238,546263261198619040310169739422539052477361187405176302303656143336165046905021975819628023922727537232186311949503263085278567,309093609473006916969083412060523562097197672650712763507825066301838179969527474598316250575504977853245169483232759,309093609473006916969050029107980867229478892372595759144466263076396396495089181484465735298260223333128768709572088,309093609473024837114838930833636437748580624963260389305413717780080802200122974270316468177104430742804368667555321,309093609473006916969050029111959453120757185509838817129640829797200045701467963223989447113405499309229035713836538,11403541417536361433308595689757104518554732697843966718911068061101580322057011742862013466604324200977575602701892004608053031982970367]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 38680268061899013970046707386361656768560874316344844730662350127247836245794362129647305628448774176388455129627438893407423723208522839854341100374526244339288022315800203754743893206858067477604398663406161745725869510964598758004210644434741602852163771953482236009288292214097624752455245440399707309325008391901924897385746895350396476901065106061937935387252069077421676170434962641565580020363707460146076832863458662738131087674044195864552787096116507517078454637829668813613841423094682918874555753971192042293005919069824431849662819367241355298521992433932765695199458967957303776318117461111679586239223203399847942731135084119668165108071118606697390219517275193057595101559995738755162621012132959424072783092506121294139354537760032358326457320813513427755776179803709193270659124254705177516219910308577222850995219306825933605579326333984342546620727977412396213987774803788554314795706470334843704161166857812677541395529026350174125873611329526785057325432961022564498926668907757544818932025972106349044664038854343103316483487794330384721381763351511705510497875362011359243178711353720973309750533833138063723005749245936373352464779152605250775821884450520405583759278300438332751156537854309695111796330933706603553603634878292918690895195260630861957714064424249769996733797656081050923267188090637429335618240613721825389028959935442182606909234322278679862346344137491891244196362547704415838350787786970678092084873429755332306656383872541078458272864234021791294425498514976990885223905087025112702116481893779613953863221829750815274253557637035823182923535855049096621179721316377756561156987020592409741840264063812041075373082626703107695699683719448557671906723275268414200173607887986002538003610525660532729746675082828080783367709184677239051921920528483616753613183624012123994630187076757897435396630289801410144409226109495012762197796901211996820526792236005227835555015771821392727509707937008936015154481548188497565809744681223126990513948504749656864256338831277110939129145794894304496754821267219464667728367549221798682299231438929963540681289965153341180407639672751622476974469885548935473487562486331025309269531048469458265083946679922625539161423474284675277390153379316876060771765590042580494373764562398433460813849242098718317893726177174414918593624716756096683339365522197132028922845364653435653935190654723085821644194518203773943135797149815059901670666247936968415808616150124295241982715563887184315905887361951888352217307796189889127141306747434724073735832716969620224156225248189410340192559481819486504594388024990349523980224613810020802148485167527394616807287922916457209987942613598401813161276298140601620703758346887725848683615461638088033420736010029948772650858177702040639096673522993527394095132227498891476966124536836228327573722602823946277632403293359232495295824411004667504790099617323979004753226481015890122432669523673550375337393875010386385191168839730596810053991036669068)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [37731153500122914669073489881041756452992879681947872437944300200541811712570653953884581076519624617437853496900]
def s20 := Replay.carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 69 s19 13824 (Replay.Compact.unpack 69 13824 1882888920492663246126026867545674640691562633603275953271055032006081692323989285442610888062957268946273790265201319052286911351256907441959660082555901912249075382225178517726719427663593947891929559750436971907542278639611306117248003855555170943606890468317814153419780334018040254561821230345202322633186922157535730259160031598400275159238833670017221008164564)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345730155203496746462261212657835135510951991634191755717596152424 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 13892
  rw [show get s20 13892 = 3618503004345730155203496746462261212657835135510951991634191755717596152424 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345730155203496746462261212657835135510951991634191755717596152424)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = true)
    (b16 : f 16 = false)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b32 : f 32 = false)
    (b33 : f 33 = false)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345730155203496746462261212657835135510951991634191755717596152424 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345730155203496746462261212657835135510951991634191755717596152424 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=31 ∨ z.val=32 ∨ z.val=40 ∨ z.val=45 ∨ z.val=47 ∨ z.val=53 ∨ z.val=58 ∨ z.val=64 ∨ z.val=66 ∨ z.val=96 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=134 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=181 ∨ z.val=204 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b16,b20,b22,b23,b26,b29,b32,b33,b48,b49,b51,b61,b65,b67,b76,b77,b86,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j8.mpr trivial)
  have b3 : plus l z d 3 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j2.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
  have b22 : plus l z d 22 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 0) (portPin (p:=z) (d:=d) (t:=l) hp 21 0 ins (by decide))
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b26 : plus l z d 26 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 0) (portPin (p:=z) (d:=d) (t:=l) hp 25 0 ins (by decide))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  have b32 : plus l z d 32 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j14.mp (eq.mp a))
  have b48 : plus l z d 48 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j15.mp (eq.mp a))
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
  have b86 : plus l z d 86 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 1) (portPin (p:=z) (d:=d) (t:=l) hp 21 1 ins (by decide))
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
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b15 b16 b20 b22 b23 b26 b29 b32 b33 b48 b49 b51 b61 b65 b67 b76 b77 b86 b90 b102 b113 b125

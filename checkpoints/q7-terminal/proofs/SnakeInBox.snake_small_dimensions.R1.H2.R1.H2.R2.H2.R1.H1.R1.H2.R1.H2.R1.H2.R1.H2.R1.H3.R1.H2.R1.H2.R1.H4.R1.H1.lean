import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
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

def near (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.union (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (near s) ≤ 2*s.length := by
  induction s with
  | nil => simp [near]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (near (y::s)) ≤ l.countP (adjacent y) + l.countP (near s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show near (y::s) x = (adjacent y x || near s x) by simp [near]]
        cases adjacent y x <;> cases near s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d)
    (b : Bool) (mono : ∀ y ∈ s, odd6 y = b) :
    cube.countP (near s) ≤ 2*s.length + cap k := by
  have a := h.split (near s)
  have c := (h.capacity.2 (!b)).2
  have u := h.union s sub
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP (shade (!b)) := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by cases b <;> cases z : odd6 x <;> simp [shade,z] at *⟩
  omega

end Wedge

namespace Wedge

set_option maxHeartbeats 1000000 in
theorem six (a : Nat) (ha : a < 64) : cube.countP (adjacent a) = 6 := by
  have uniform : ∀ x : Fin 64, cube.countP (adjacent x.val) = 6 := by decide
  exact uniform ⟨a,ha⟩

-- Translate by a. Only the nonzero displacement of the two centers matters.
theorem two (a b : Nat) (ha : a < 64) (hb : b < 64) (ab : a ≠ b) :
    cube.countP (fun x => adjacent a x && adjacent b x) ≤ 2 := by
  let axes : List Nat := [1,2,4,8,16,32]
  have small : ∀ d : Fin 64, d.val ≠ 0 → (axes.filter (adjacent d.val)).length ≤ 2 := by
    decide
  have nz : b ^^^ a ≠ 0 := by
    intro h
    apply ab
    have t := congrArg (fun z => b ^^^ z) h
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] using t
  have lt : b ^^^ a < 64 := Nat.xor_lt_two_pow (n := 6) hb ha
  rw [List.countP_eq_length_filter]
  let candidates := (axes.filter (adjacent (b ^^^ a))).map (fun i => a ^^^ i)
  have bound : candidates.length ≤ 2 := by
    unfold candidates
    rw [List.length_map]
    exact small ⟨_,lt⟩ nz
  refine Nat.le_trans ((List.nodup_range.sublist List.filter_sublist).length_le_of_subset ?_) bound
  intro x h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2
  refine List.mem_map.mpr ⟨a ^^^ x,List.mem_filter.mpr ⟨List.contains_iff_mem.mp h₁,?_⟩,?_⟩
  · rw [adjacent,Nat.xor_assoc,← Nat.xor_assoc a,Nat.xor_self,Nat.zero_xor]
    exact h₂
  · rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem triple (d : List Nat) (nd : d.Nodup) (sz : 5 ≤ d.length) (c : Nat → Bool) :
    ∃ a b z, a ∈ d ∧ b ∈ d ∧ z ∈ d ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ c a = c b ∧ c a = c z := by
  have split (xs : List Nat) :
      (xs.filter c).length + (xs.filter (fun x => !c x)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases h : c x <;> simp [h] <;> omega
  have large : ∃ t : Bool, 3 ≤ (d.filter (fun x => c x == t)).length := by
    by_cases h : 3 ≤ (d.filter c).length
    · exact ⟨true, by simpa using h⟩
    · have h' : 3 ≤ (d.filter (fun x => !c x)).length := by
        have := split d
        omega
      exact ⟨false, by simpa using h'⟩
  obtain ⟨t,ht⟩ := large
  have hn : (d.filter (fun x => c x == t)).Nodup := nd.filter (fun x => c x == t)
  have hm (a : Nat) (h : a ∈ d.filter (fun x => c x == t)) : a ∈ d ∧ c a = t :=
    ⟨(List.mem_filter.mp h).1, eq_of_beq (List.mem_filter.mp h).2⟩
  generalize d.filter (fun x => c x == t) = xs at ht hn hm
  revert ht hn hm
  match xs with
  | a :: b :: z :: _ =>
    intro _ hn hm
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    have hz := hm z (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    exact ⟨a, b, z, ha.1, hb.1, hz.1, hn.1.1, hn.1.2.1, hn.2.1.1,
      ha.2.trans hb.2.symm, ha.2.trans hz.2.symm⟩
  | [] | [_] | [_, _] => simp


def overlap (a b : Nat) := cube.countP (fun x => adjacent a x && adjacent b x)

-- The first two terms of inclusion-exclusion suffice, even if a column
-- neighbors all three ports.
theorem coverBound (a b c : Nat) :
    cube.countP (adjacent a) + cube.countP (adjacent b) + cube.countP (adjacent c) ≤
    cube.countP (near [a,b,c]) + overlap a b + overlap a c + overlap b c := by
  unfold overlap
  generalize cube = l
  induction l with
  | nil => simp
  | cons x xs ih =>
    have eq : near [a,b,c] x = (adjacent a x || adjacent b x || adjacent c x) := by
      simp [near,Bool.or_assoc]
    simp only [List.countP_cons,eq]
    cases adjacent a x <;> cases adjacent b x <;> cases adjacent c x <;> simp <;> omega

theorem recover (x : Nat) (hx : x < 64) : ∃ u : Word 6, pack u = x := by
  have all : ∀ y : Fin 64, pack (fun i : Fin 6 => y.val.testBit i.val) = y.val := by decide
  exact ⟨_,all ⟨x,hx⟩⟩

def Port (p : Path) (u : Word 6) : Prop :=
  ∃ i j, (p i).1 ≠ (p j).1 ∧ (p i).2 = u ∧ (p j).2 = u
def Near (u v : Word 6) : Prop := u ≠ v ∧ ∃ x, wordAdj u x ∧ wordAdj v x
def Fork (p : Path) : Prop :=
  ∃ u v w, Port p u ∧ Port p v ∧ Port p w ∧ Near u v ∧ Near u w ∧ v ≠ w

theorem liftNear (u v : Word 6) (a b : Nat) (hu : pack u = a) (hv : pack v = b)
    (ab : a ≠ b) (pos : 0 < overlap a b) : Near u v := by
  refine ⟨fun e => ab (hu.symm.trans ((congrArg pack e).trans hv)), ?_⟩
  rw [overlap,List.countP_eq_length_filter] at pos
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨mem,ex⟩ := List.mem_filter.mp hx
  obtain ⟨z,ez⟩ := recover x (List.mem_range.mp mem)
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ex
  exact ⟨z,(adj_pack _ _).mp (by rw [hu,ez]; exact ha),
           (adj_pack _ _).mp (by rw [hv,ez]; exact hb)⟩

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.port (h : Sheet p k w d) (a : Nat) (ha : a ∈ d) :
    ∃ u, Port p u ∧ pack u = a := by
  obtain ⟨i,j,_,u,v,neq⟩ := (h.ports a).mp ha
  exact ⟨(p i).2,⟨i,j,neq,rfl,pack_injective (v.trans u.symm)⟩,u⟩

theorem Near.symm {u v} (h : Near u v) : Near v u := by
  obtain ⟨ne,x,hx,hy⟩ := h
  exact ⟨ne.symm,x,hy,hx⟩


end Wedge
namespace Wedge

def jumps : List Bool → Nat
  | [] => 0
  | x :: xs => changes x xs

theorem skipRun (b : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate n b ++ xs) = changes b xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,changes,ih]

theorem stepRun (b t : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate (n+1) t ++ xs) =
    (if b = t then 0 else 1) + changes t xs := by
  rw [List.replicate_succ,List.cons_append,changes,skipRun]

theorem lastRun (b t : Bool) (n : Nat) :
    changes b (List.replicate (n+1) t) = (if b = t then 0 else 1) := by
  simpa only [List.append_nil,changes,Nat.add_zero] using stepRun b t n []

theorem jumpsRun (b : Bool) (n : Nat) (xs : List Bool) :
    jumps (List.replicate (n+1) b ++ xs) = changes b xs := by
  rw [List.replicate_succ,List.cons_append,jumps,skipRun]


end Wedge
namespace Wedge

def Carries (s : Fin 52 → Bool) (q : Fin 52 → Word 6) (n : Nat) :=
  ∃ i j, s i ≠ s j ∧ q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)

theorem Carries.port {s : Fin 52 → Bool} {q : Fin 52 → Word 6} {k n : Nat}
    {w d : List Nat} (h : Carries s q n) (lt : n < 64)
    (sh : Sheet (fun i => (s i,q i)) k w d) : n ∈ d := by
  obtain ⟨i,j,ne,u,v⟩ := h
  have tab : ∀ x : Fin 64, pack (fun h : Fin 6 => x.val.testBit h.val) = x.val := by decide
  have eq := tab ⟨n,lt⟩
  have a : pack (q i) = n := (congrArg pack u).trans eq
  have b : pack (q j) = n := (congrArg pack v).trans eq
  apply (sh.ports n).mpr
  rcases (sh.good.2 i j).mp (Or.inr ⟨ne,u.trans v.symm⟩) with e|e
  · exact ⟨i,j,e,a,b,ne⟩
  · exact ⟨j,i,e,b,a,Ne.symm ne⟩


end Wedge
section
namespace Wedge.Glued
open Wedge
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
          unfold Wedge.Glued.near at edge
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

end Wedge.Glued

end
section
namespace Wedge.Glued
open  Wedge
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
    simp [e,col,adj_pack]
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

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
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

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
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

end Wedge.Glued

end
section
namespace Wedge
open Wedge

set_option maxHeartbeats 2000000 in
theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

set_option maxHeartbeats 2000000 in
theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (near s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP odd6 := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (near s)
  have b := (oddBudget h hk).2
  omega

end Wedge

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000 in
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
set_option maxHeartbeats 3000000 in
def demand (s l : List Nat) := ((l.map (mult s)).sum)
set_option maxHeartbeats 3000000 in
def outside (s : List Nat) (x : Nat) := decide (mult s x = 0)
set_option maxHeartbeats 3000000 in
def extra (s l : List Nat) := (l.map fun x => mult s x - 1).sum
set_option maxHeartbeats 3000000 in
def pool (s l : List Nat) := l.countP fun x => decide (0 < mult s x)
set_option maxHeartbeats 3000000 in
def side (b : Bool) := cube.filter (shade b)
set_option maxHeartbeats 3000000 in
def losses (s w : List Nat) (b : Bool) :=
  ((side b).filter fun x => !w.contains x).countP (outside s) +
  extra s ((side b).filter w.contains)
set_option maxHeartbeats 3000000 in
theorem debit (s w l : List Nat) :
    pool s l + ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.filter fun x => !w.contains x).length + demand s (l.filter w.contains) := by
  induction l with
  | nil => simp [pool,extra,demand]
  | cons x l ih =>
    cases hx : w.contains x <;> by_cases hz : mult s x = 0 <;>
      simp only [pool,extra,demand,List.countP_cons,List.filter_cons,List.map_cons,List.sum_cons,
        hx,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,
        outside,decide_eq_true_eq] at * <;> (repeat' split) <;> omega
set_option maxHeartbeats 3000000 in
theorem countMore (x : Nat) (s l : List Nat) :
    demand (x::s) l = l.countP (adjacent x) + demand s l := by
  induction l with
  | nil => simp [demand]
  | cons z l ih =>
    simp only [demand,List.map_cons,List.sum_cons,List.countP_cons,mult] at *
    split <;> omega
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 3000000 in
theorem paid (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    demand s ((side b).filter w.contains) ≤ 2*s.length := by
  induction s with
  | nil =>
    have zero (l : List Nat) : demand [] l = 0 := by
      induction l <;> simp_all only [demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        mult,List.countP_nil,Nat.zero_add]
    rw [zero]; simp
  | cons x s ih =>
    have nd : (side b).Nodup := List.nodup_range.sublist List.filter_sublist
    have one : ((side b).filter w.contains).countP (adjacent x) ≤ w.countP (adjacent x) := by
      simp only [List.countP_eq_length_filter]
      apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
      intro z hz
      simp only [List.mem_filter,List.contains_iff_mem] at hz ⊢
      exact ⟨hz.1.2,hz.2⟩
    have := h.degree x (sub (by simp))
    have := ih (fun _ hz => sub (List.mem_cons_of_mem _ hz))
    rw [countMore,List.length_cons]
    omega
set_option maxHeartbeats 3000000 in
theorem cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    pool s (side b) + losses s w b ≤ cap k + 2*s.length := by
  have a := (h.capacity.2 b).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side b).filter fun x => !w.contains x).length ≤ cap k := by
    simpa only [side,emptyCols,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  exact Nat.add_le_add bound (paid h s sub b)
set_option maxHeartbeats 3000000 in
theorem oddCut (h : Sheet p k w d) (hk : k%2=1) (s : List Nat) (sub : s ⊆ d) :
    pool s (side true) + losses s w true + bit (col p 0) ≤ cap k + 2*s.length := by
  have a := (oddBudget h hk).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side true).filter fun x => !w.contains x).length + bit (col p 0) = cap k := by
    simpa [side,emptyCols,shade,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  have := paid h s sub true
  omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000 in
theorem charge5_0 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge5_1 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true + bit (col p 0) ≤ 1 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge6_0 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true ≤ 2 := by
  have t := cut h _ sub true
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge6_1 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true ≤ 1 := by
  have t := cut h _ sub true
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_0 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 24, 40, 48] ⊆ d) :
    losses [0, 24, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 24, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_1 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 36, 40, 48] ⊆ d) :
    losses [0, 36, 40, 48] w true + bit (col p 0) ≤ 3 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 36, 40, 48] (side true) = 15 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_2 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 20, 40, 48] ⊆ d) :
    losses [0, 20, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 20, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_3 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 60, 12, 48] ⊆ d) :
    losses [0, 60, 12, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 60, 12, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
def penalty (s w : List Nat) (x : Nat) :=
  if w.contains x then mult s x - 1 else if mult s x = 0 then 1 else 0
theorem sumLoss (s w l : List Nat) :
    ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp [extra]
  | cons x l ih =>
    cases a : w.contains x <;>
      simp only [List.filter_cons,a,penalty,extra,List.map_cons,List.sum_cons,Bool.not_true,
         Bool.not_false,Bool.false_eq_true,if_true,if_false,List.countP_cons,outside,decide_eq_true_eq] at *
    all_goals omega
theorem point (s w l : List Nat) (x : Nat) (hx : x ∈ l) :
    penalty s w x ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    have := ih h
    omega
theorem pair (s w l : List Nat) (x y : Nat) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    penalty s w x + penalty s w y ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h <;> rcases List.mem_cons.mp hy with rfl|k
    · contradiction
    · have := point s w l y k; omega
    · have := point s w l x h; omega
    · have := ih h k; omega
def regular (s w : List Nat) (x : Nat) := penalty s w x = 0
variable {p : Path} {k : Nat} {w d : List Nat}
theorem pairCut (h : Sheet p k w d) (hk : k=5 ∨ k=6) (sub : [0,12,48] ⊆ d)
    (x y : Nat) (hx : x ∈ side true) (hy : y ∈ side true) (ne : x ≠ y) :
    regular [0,12,48] w x ∨ regular [0,12,48] w y := by
  have a : losses [0,12,48] w true ≤ 1 := by
    rcases hk with rfl|rfl
    · have := charge5_1 h sub; omega
    exact charge6_1 h sub
  unfold losses at a
  rw [sumLoss] at a
  have := pair [0,12,48] w _ x y hx hy ne
  unfold regular; omega
theorem endCut (h : Sheet p 5 w d) (sub : [0,12,48] ⊆ d)
    (x : Nat) (hx : x ∈ side true) (odd : odd6 (col p 0)) :
    regular [0,12,48] w x := by
  have a := charge5_1 h sub
  unfold losses bit at a
  rw [sumLoss,if_pos odd] at a
  have := point [0,12,48] w _ x hx
  unfold regular; omega

end Wedge.Slack

end
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 2000000 in
def miss (w : List Nat) (x : Nat) := ((List.range x).filter fun y => !w.contains y).length
set_option maxHeartbeats 2000000 in
def hole (x : Nat) := 345+x
set_option maxHeartbeats 2000000 in
def threshold (x j : Nat) := 408+18*x+j
set_option maxHeartbeats 2000000 in
noncomputable def counter (w : List Nat) (f : Assignment) (n : Nat) : Bool :=
  if n ≤ 344 then f n else if n ≤ 408 then !(w.contains (n-345))
  else decide ((n-409)%18+1 ≤ miss w ((n-409)/18))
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
  value : ∀ x j, x≤64 → 1≤j → j≤18 → (f (threshold x j) = true ↔ j ≤ miss w x)
set_option maxHeartbeats 2000000 in
theorem counterOK (w : List Nat) (f : Assignment) : Counts (counter w f) w := by
  constructor
  · intro x hx
    rw [counter,if_neg (by unfold hole;omega),if_pos (by unfold hole;omega)]
    simp [hole]
  intro x j _ h l
  unfold counter threshold
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
      show (408+18*x+j-409)%18+1=j by omega,show (408+18*x+j-409)/18=x by omega]
set_option maxHeartbeats 2000000 in
theorem stayC (h : Counts f w) (x j : Nat) (hx : x < 64) (ok : 1≤j ∧ j≤18) :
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
theorem incC (h : Counts f w) (x j : Nat) (ok : x<64 ∧ 2≤j ∧ j≤18) :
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
theorem capC {p : Path} {d} (s : Sheet p 5 w d) (h : Counts f w) :
    Valid f (neg (threshold 64 18)) := by
  apply negOk
  rw [ne_eq,h.value _ _ (by decide) (by decide) (by decide)]
  have b : miss w 64 = 12+5 := s.capacity.1
  omega

end Wedge.Glued

end
section
namespace CertFive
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
end CertFive

namespace CertFive
open Wedge
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,12,48]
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

abbrev columns := Wedge.Slack.side
abbrev mult := Wedge.Slack.mult ports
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

end CertFive

open Wedge
namespace Q7.FiveReach
open  CertFive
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
  sh : Wedge.Sheet p 5 t d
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
          unfold CertFive.near at edge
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

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open  CertFive Wedge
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
  rw [←h.ord.2,CertFive.near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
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
  unfold CertFive.near at e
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

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open  CertFive Wedge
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


end Q7.FiveReach

end
section
namespace Q7.FiveReach
open Wedge CertFive
open scoped Classical
noncomputable def start (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else decide (n-281 ∈ d)
noncomputable def middle (p : Path) (d t : List Nat) (n : Nat) : Bool :=
  if n ≤ 1578 then Wedge.Glued.counter t (start p d) n else Wedge.Glued.phase p (n-1578)
noncomputable def total (t : List Nat) (p : Path) (d : List Nat) :=
  Wedge.Glued.extend p (middle p d t) 1706
variable {p : Path} {d t : List Nat}
theorem small (n : Nat) (b : n ≤ 1578) :
    total t p d n = Wedge.Glued.counter t (start p d) n := by
  unfold total Wedge.Glued.extend
  rw [if_pos (by omega),middle,if_pos b]
theorem beforeF {x : Nat} (b : x ≤ 280) : total t p d x = assign p x := by
  rw [small _ (by omega),Wedge.Glued.counter,if_pos (by omega),start,if_pos b]
theorem counters : Wedge.Glued.Counts (total t p d) t := by
  constructor
  · intro x hx
    rw [small _ (by unfold Wedge.Glued.hole;omega)]
    exact (Wedge.Glued.counterOK _ _).empty _ hx
  intro x j hx hj jl
  rw [small _ (by unfold Wedge.Glued.threshold;omega)]
  exact (Wedge.Glued.counterOK _ _).value _ _ hx hj jl
theorem basePhysical (x : Nat) (b : Wedge.Glued.inside x) : middle p d t x = Wedge.Glued.assign p x := by
  unfold Wedge.Glued.inside at b
  rw [middle,if_pos (by omega),Wedge.Glued.counter,if_pos (by omega),start,if_pos (by omega)]
  unfold assign Wedge.Glued.assign
  simp only [decide_eq_decide,if_pos b.2] <;> rfl
theorem labels : Wedge.Glued.Labels (total t p d) (Wedge.Glued.ind 1706) p 3 ∧
    Wedge.Glued.Labels (total t p d) (Wedge.Glued.ind 2090) p 5 :=
  (Wedge.Glued.extendLabels (n:=1706) (by decide) (basePhysical (p:=p) (d:=d) (t:=t))).2

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open Wedge CertFive
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def D (x : Nat) := 281+x
set_option maxHeartbeats 3000000 in
theorem delta (x : Nat) (b : x<64) : total t p d (D x) = true ↔ x ∈ d := by
  rw [small _ (by unfold D;omega),Wedge.Glued.counter,if_pos (by unfold D;omega),start,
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
    rcases Wedge.close h.ord (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
variable {r : List Nat} (sub : r ⊆ d)
include sub
set_option maxHeartbeats 3000000 in
theorem uniqueC (size : r.length=4) (nd : r.Nodup) (x y : Nat)
    (ok : x<64 ∧ y<64 ∧ x ∉ r ∧ y ∉ r ∧ x≠y) :
    Valid (total t p d) ((neg (slot x 0) ||| neg (slot x 1)) ||| (neg (slot y 0) ||| neg (slot y 1))) := by
  by_cases a : x ∈ d
  · apply right;apply absent h y ok.2.1;intro b
    have nd2 : (x::y::r).Nodup := by simp [ok.2.2.2.2,ok.2.2.1,ok.2.2.2.1,nd]
    have s : x::y::r ⊆ d := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|u
      · exact a
      rcases List.mem_cons.mp u with rfl|v
      · exact b
      exact sub v
    have := List.Nodup.length_le_of_subset nd2 s
    simp [size,h.sh.size] at this
  exact left (absent h x ok.1 a)

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open CertFive Wedge
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def regularClause (x s : Nat) :=
  if mult x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x s)
include h
set_option maxHeartbeats 3000000 in
theorem reg (x s : Nat) (e : eligible x s) (r : Wedge.Slack.regular ports t x) :
    Valid (total t p d) (regularClause x s) := by
  have b : x<64 := List.mem_range.mp (List.mem_filter.mp e.1).1
  change (if t.contains x then mult x - 1 else if mult x = 0 then 1 else 0) = 0 at r
  unfold regularClause
  split
  · rename_i z
    have hx : x ∈ t := by
      apply Classical.byContradiction; intro m
      simp [m,z] at r
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  · rename_i z
    have m : x ∉ t := by
      intro hx
      have := e.2.2
      simp [hx] at r; omega
    have u := e.2.1
    apply negOk
    rw [beforeF (by unfold slot;omega)]
    intro a
    apply m; apply (h.present_iff b).mp
    rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
    · exact Or.inl a
    exact Or.inr a
set_option maxHeartbeats 3000000 in
theorem jointC (x s y a : Nat) (ok : eligible x s ∧ eligible y a ∧ x ≠ y) :
    Valid (total t p d) (regularClause x s ||| regularClause y a) := by
  rcases Wedge.Slack.pairCut h.sh (Or.inl rfl) h.sub x y ok.1.1 ok.2.1.1 ok.2.2 with r|r
  · exact left (reg h _ _ ok.1 r)
  exact right (reg h _ _ ok.2.1 r)
set_option maxHeartbeats 3000000 in
theorem endpointC (x s y a : Nat) (ok : eligible x s ∧ y<64 ∧ a<2 ∧ odd6 y) :
    Valid (total t p d) (regularClause x s ||| neg (endpoint y a)) := by
  obtain ⟨e,b,u,o⟩ := ok
  by_cases m : total t p d (endpoint y a)
  · rw [beforeF (by unfold endpoint;omega),atEnd b u] at m
    apply left; apply reg h _ _ e
    apply Wedge.Slack.endCut h.sh h.sub _ e.1
    have q := (Wedge.oddBudget h.sh (by decide)).1
    unfold endCol at m
    split at m
    · rw [m];exact o
    rw [q,m];exact o
  exact right (negOk m)
set_option maxHeartbeats 3000000 in
theorem missingC (x : Nat) (b : x<64) :
    Valid (total t p d) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (Wedge.Glued.hole x)) := by
  by_cases hx : x ∈ t
  · apply left
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  exact right (posOk ((counters.empty _ b).mpr hx))

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open CertFive Wedge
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



end Q7.FiveReach

end
section
namespace Wedge.Glued
open Wedge
open Q7.FiveReach (middle basePhysical)
variable {p : Path}
theorem phaseTotal (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (Q7.FiveReach.total t0 p d)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [1578+x,1578+z]) := by
  let f := Q7.FiveReach.total t0 p d
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f Q7.FiveReach.total extend
    rw [if_pos (by unfold inside at bv;omega)]
    exact basePhysical _ bv
  have ext (v : Nat) (bv : inside v) : f (1578+v) = phase p v := by
    unfold inside at bv
    unfold f Q7.FiveReach.total extend
    rw [if_pos (by omega),middle,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (1578+x)
          · exact anyOk (x:=1578+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=1578+x) (by simp) (negOk h)
        · by_cases h : f (1578+x)
          · exact anyOk (x:=1578+x) (by simp) (posOk h)
          · exact anyOk (x:=1578+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued

end
section
namespace Wedge.Fifth
open Wedge CertFive Q7.FiveReach
def Fits (r xs d : List Nat) := ∃ x ∈ xs, x ∈ d ∧ d ⊆ r ++ [x]
variable {r xs d t : List Nat} {p : Path}
theorem pick (fit : Fits r xs d) (ok : ∀ x ∈ xs, x<64) :
    CertFive.Valid (Q7.FiveReach.total t p d) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨x,a,b,_⟩ := fit
  exact anyOk (g:=fun x => pos (D x)) a (posOk ((delta _ (ok _ a)).mpr b))
theorem gone (h : Physical d t p) (fit : Fits r xs d) (y : Nat)
    (ok : y<64 ∧ y ∉ r ∧ y ∉ xs) :
    CertFive.Valid (Q7.FiveReach.total t p d) (neg (slot y 0) ||| neg (slot y 1)) := by
  apply absent h _ ok.1
  obtain ⟨x,a,_,b⟩ := fit
  intro m
  have z := (List.mem_append.mp (b m)).resolve_left ok.2.1
  exact ok.2.2 ((List.mem_singleton.mp z).symm ▸ a)

end Wedge.Fifth

end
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
namespace Q7.FiveReach.Reuse27
open CertFive Wedge Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 37933755179011))) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4374789) (leaf 8246941245443))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21442020302851) (.fork (leaf 13745036271623) (leaf 13745036271621))) (.fork (leaf 653673446877058986332691415044) (.fork (leaf 4227337) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 24740152582149) (.fork (leaf 42334217707533) (leaf 42334217674757))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25839664226311) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 4374799) (leaf 18143082831881)))) (.fork (.fork (leaf 44532435656719) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4342033) (.fork (leaf 46732801122309) (leaf 85214231765019)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4292891) (leaf 4342043))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870927)) (.fork (leaf 35736342749201) (leaf 35736342732817))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35736342700049) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (leaf 727958917284660587363893002246) (.fork (leaf 4210983) (leaf 32438747504683))) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4243755) (leaf 95111044505643))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253)))) (.fork (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (leaf 4309293) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4374831)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 63225610018867) (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028))) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 4243765) (leaf 767577834835439091427274276886)))) (.fork (.fork (leaf 767577834835439091427274276902) (.fork (leaf 35738356228151) (leaf 4210999))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 35737953542169) (leaf 772530199529254877038446444568))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374841) (.fork (leaf 32439015923739) (leaf 33539064504365))) (.fork (leaf 35738221977645) (.fork (leaf 33538661785629) (leaf 35738356244527)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (leaf 70927023349823) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54430859288579) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 51132995575877) (leaf 4342085)))) (.fork (.fork (leaf 4391237) (.fork (leaf 50033081294923) (leaf 58829174317131))) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 4211019) (leaf 4309323))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342091) (.fork (leaf 4391243) (leaf 822053845287203943693542785036))) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053845287149898848545570828) (leaf 4243789)))) (.fork (.fork (leaf 4342093) (.fork (leaf 61028197556239) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879)) (.fork (leaf 4211023) (leaf 62127843434573))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535523155985) (.fork (leaf 62127843434513) (leaf 62127843418129))) (.fork (leaf 48934106603603) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 51133398212635) (.fork (leaf 861672762837928402911926845468) (leaf 4325725))) (.fork (leaf 52232909938767) (.fork (leaf 69825364418639) (leaf 4366867))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124801751228515) (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834))) (.fork (leaf 4276579) (.fork (leaf 4391267) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 61029942616163) (leaf 891386950410702958152473182248))) (.fork (leaf 4276585) (.fork (leaf 4358505) (leaf 61030076801099))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 58830516477995) (.fork (leaf 62129722712109) (leaf 62129722662957))) (.fork (leaf 62129722466349) (.fork (leaf 69826572574827) (leaf 69826572574823)))) (.fork (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (leaf 69826438094895) (.fork (leaf 70927023743087) (leaf 911196409186092209084383756336))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))) (.fork (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513))) (.fork (.fork (leaf 4391281) (leaf 69826975260727)) (.fork (leaf 69826975162455) (leaf 69826975031351))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 137997233119347) (leaf 137997233119339))) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 4268551)))) (.fork (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4235779) (leaf 4391295))) (.fork (leaf 70927023743041) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523))) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4473221))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 91818415939715) (.fork (leaf 91818818592899) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)))) (.fork (.fork (leaf 4407687) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))) (.fork (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 88520954880137) (leaf 128106594902153)) (.fork (leaf 85221614641283) (leaf 85221748859011))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 113811198713999) (leaf 113811198697607))) (.fork (leaf 113811198828687) (.fork (leaf 114912857825423) (leaf 131405532487823))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))) (.fork (.fork (leaf 990414902064898750246649168008) (.fork (leaf 123709085196433) (leaf 4424081))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 99516339658901) (leaf 99516071190661)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189))) (.fork (leaf 4440469) (.fork (leaf 100615582834823) (leaf 118207768879239))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118209782161559) (.fork (leaf 1005271996146404660473263865878) (leaf 101717107744919))) (.fork (leaf 4456855) (.fork (leaf 119307280490633) (leaf 1010224360840251973481186525208)))) (.fork (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)) (.fork (leaf 123709622067353) (leaf 4424089))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4489629) (leaf 105014032031895))) (.fork (leaf 123705863954585) (.fork (leaf 123705863938201) (leaf 123705863905425))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123708011454617) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643)))) (.fork (.fork (leaf 129204361732267) (.fork (leaf 95119232770093) (leaf 95119232573485))) (.fork (.fork (leaf 97318390243373) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 130303738880045))) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 97318524526761))) (.fork (leaf 97318524526737) (.fork (leaf 97318390276241) (leaf 132503030833321))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756))) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 135802505322647))) (.fork (leaf 135801968320663) (.fork (leaf 1084492905179650891422031331382) (leaf 101717107974313))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136901614297269) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (leaf 136901614297241) (.fork (leaf 101716973658265) (leaf 136901614280873)))) (.fork (.fork (leaf 136901614280857) (.fork (leaf 136901614182553) (leaf 138001528610971))) (.fork (leaf 139100906021037) (.fork (leaf 139100905971885) (leaf 105015911309487))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105015642808479) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 1119166712108040132263515553860))) (.fork (.fork (leaf 114912724066501) (leaf 119311307448517)) (.fork (leaf 4424133) (leaf 4473285))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 113812943986823))) (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)))) (.fork (.fork (leaf 119311441666247) (.fork (leaf 4407751) (leaf 1129071441495734758279226654792))) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289))) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 1134023806189564056888371396682))) (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 4407755) (leaf 4587979))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883411369896696709196) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4587981)))) (.fork (.fork (leaf 122609439695047) (.fork (leaf 131406606491851) (leaf 122609439694991))) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 123710025113807) (leaf 4407759))) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 123709085573265) (leaf 123709085556937))) (.fork (.fork (leaf 114912724066449) (leaf 123709085556881)) (.fork (leaf 123709085524113) (leaf 135804653068487))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 136903762026697) (leaf 136903762026649))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407790235) (.fork (leaf 123709890978005) (leaf 123709890977997)))) (.fork (.fork (leaf 139103322218715) (.fork (leaf 139103322218709) (leaf 139103322218701))) (.fork (leaf 139103322218653) (.fork (leaf 141304224555229) (leaf 123710025195727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123710025162959) (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630))) (.fork (leaf 4407775) (.fork (leaf 4587999) (leaf 1188499817268446144018875940960)))) (.fork (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))) (.fork (leaf 4563499) (.fork (leaf 127008962797667) (leaf 127008828317795)))) (.fork (.fork (leaf 127008828055651) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 128108474425541) (leaf 128108608643239))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 128108608430249))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 138004750229731))) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 139104127393965))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 135806129692899) (leaf 139104933028083))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 141304224751861) (leaf 136905775538359))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 1247920940039696207939779362936))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 139105067229403))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067229371) (.fork (leaf 139105067163867) (leaf 139105067163835))) (.fork (leaf 139105067245789) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4522493))) (.fork (.fork (leaf 4432411) (leaf 141304224751841)) (.fork (leaf 1267728283084220674327277207680) (leaf 4489729))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313))) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1318945))) (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1515577))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))) (.fork (leaf 1630279) (.fork (leaf 1663051) (leaf 1679437)))) (.fork (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1810525))) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1957999))) (.fork (leaf 1974385) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 137998441078801))) (.fork (leaf 99516070404121) (.fork (leaf 138000991215671) (leaf 9664815120))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 13422911560)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912572540))) (.fork (.fork (leaf 9866182672) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416))))) :=
  ⟨⟨⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 59 0 (by decide)),⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336))) (.fork (leaf 117657408552976) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (leaf 13422977096) (.fork (leaf 16644202616) (leaf 16912638076))))) :=
  ⟨⟨⟨(jointC h 7 0 35 0 (by decide)),⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩,⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩,⟨(jointC h 8 1 35 0 (by decide)),⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12215148598) (.fork (leaf 13423108168) (leaf 16643981347)))) (.fork (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677491246))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286))))) :=
  ⟨⟨⟨(jointC h 16 0 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩,⟨(jointC h 16 1 26 0 (by decide)),⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩,⟨(jointC h 22 0 35 0 (by decide)),⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117659421818926) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (leaf 100067638165556) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 109963377180726))))) :=
  ⟨⟨⟨(jointC h 22 0 42 0 (by decide)),⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩,⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 35 0 (by decide)),⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩,⟨(jointC h 25 0 59 0 (by decide)),⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 136351656640566))) (.fork (leaf 138550679928886) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13825065027) (.fork (leaf 16643981379) (leaf 112163608428616))) (.fork (.fork (leaf 113263120072776) (leaf 117661166649416)) (.fork (leaf 136352864600136) (leaf 138551887888456))))) :=
  ⟨⟨⟨(jointC h 26 0 37 0 (by decide)),⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩⟩,⟨(jointC h 26 0 61 0 (by decide)),⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 0 59 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩,⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113263388508236) (.fork (leaf 136353133035596) (leaf 138552156323916))) (.fork (leaf 136353267253326) (.fork (leaf 138552290541646) (leaf 136353804124246)))) (.fork (.fork (leaf 138555109113976) (.fork (leaf 2236427) (leaf 2236555))) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 3022859))))) :=
  ⟨⟨⟨(jointC h 37 0 38 0 (by decide)),⟨(jointC h 37 0 59 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩⟩,⟨(jointC h 38 0 59 0 (by decide)),⟨(jointC h 38 0 61 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 59 0 61 0 (by decide)),⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩,⟨(endpointC h 4 0 31 0 (by decide)),⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481611))) (.fork (leaf 3481739) (.fork (leaf 3580043) (leaf 3743883)))) (.fork (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 3940491))) (.fork (leaf 4137099) (.fork (leaf 20335165456) (leaf 21543125008))))) :=
  ⟨⟨⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 0 19 1 (by decide))⟩⟩,⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 37 1 (by decide)),⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩,⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764350480) (.fork (leaf 25703874576) (leaf 28522446864))) (.fork (leaf 30938365968) (.fork (leaf 32280543248) (leaf 33891155984)))) (.fork (.fork (leaf 2629779) (.fork (leaf 3350675) (leaf 3580051))) (.fork (leaf 3596435) (.fork (leaf 2236579) (leaf 2465827))))) :=
  ⟨⟨⟨(endpointC h 7 0 55 0 (by decide)),⟨(endpointC h 7 0 62 0 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩,⟨(endpointC h 7 0 37 1 (by decide)),⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 31 0 (by decide)),⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩,⟨(endpointC h 8 1 26 1 (by decide)),⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 3022883))) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481635)))) (.fork (.fork (leaf 3481763) (.fork (leaf 3580067) (leaf 3743907))) (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 3940515) (leaf 4137123))))) :=
  ⟨⟨⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩,⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322145326) (.fork (leaf 21543370798) (leaf 22348677166))) (.fork (leaf 23019765806) (.fork (leaf 24764596270) (leaf 26912079918)))) (.fork (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 30670176302))) (.fork (leaf 30938611758) (.fork (leaf 31072829486) (leaf 33891401774))))) :=
  ⟨⟨⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 37 0 (by decide))⟩⟩,⟨(endpointC h 22 0 42 0 (by decide)),⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 11 1 (by decide)),⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩⟩,⟨(endpointC h 22 0 37 1 (by decide)),⟨(endpointC h 22 0 38 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543419956) (.fork (leaf 22348726324) (leaf 24764645428))) (.fork (leaf 26912129076) (.fork (leaf 27448999988) (leaf 28522741812)))) (.fork (.fork (leaf 28925394996) (.fork (leaf 30670225460) (leaf 30938660916))) (.fork (leaf 31072878644) (.fork (leaf 32280838196) (leaf 33891450932))))) :=
  ⟨⟨⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 37 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩,⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩⟩,⟨(endpointC h 25 0 38 1 (by decide)),⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764661814) (.fork (leaf 26912145462) (leaf 28522758198))) (.fork (leaf 30670241846) (.fork (leaf 30938677302) (leaf 32280854582)))) (.fork (.fork (leaf 33891467318) (.fork (leaf 2236611) (leaf 2629699))) (.fork (leaf 2629827) (.fork (leaf 2728003) (leaf 3022915))))) :=
  ⟨⟨⟨(endpointC h 26 0 55 0 (by decide)),⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩⟩,⟨(endpointC h 26 0 35 1 (by decide)),⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 59 1 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩,⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3350723))) (.fork (leaf 3481667) (.fork (leaf 3481795) (leaf 3580099)))) (.fork (.fork (leaf 3743939) (.fork (leaf 3776579) (leaf 3776707))) (.fork (.fork (leaf 3940547) (leaf 4137155)) (.fork (leaf 18322358344) (leaf 21543583816))))) :=
  ⟨⟨⟨(endpointC h 32 0 7 1 (by decide)),⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩⟩,⟨(endpointC h 32 0 19 1 (by decide)),⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764809288) (.fork (leaf 25704333384) (leaf 26912292936))) (.fork (leaf 28522905672) (.fork (leaf 28925558856) (leaf 30938824776)))) (.fork (.fork (leaf 32281002056) (.fork (leaf 33891614792) (leaf 34160050248))) (.fork (leaf 20335657036) (.fork (leaf 21543616588) (leaf 24764842060))))) :=
  ⟨⟨⟨(endpointC h 35 0 55 0 (by decide)),⟨(endpointC h 35 0 62 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩,⟨(endpointC h 35 0 19 1 (by decide)),⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 47 1 (by decide)),⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩⟩,⟨(endpointC h 37 0 22 0 (by decide)),⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25704366156) (.fork (leaf 26912325708) (leaf 27449196620))) (.fork (leaf 28522938444) (.fork (leaf 32281034828) (leaf 33891647564)))) (.fork (.fork (leaf 18322407502) (.fork (leaf 20335673422) (leaf 21543632974))) (.fork (.fork (leaf 24764858446) (leaf 26912342094)) (.fork (leaf 28522954830) (leaf 30938873934))))) :=
  ⟨⟨⟨(endpointC h 37 0 62 0 (by decide)),⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 11 1 (by decide))⟩⟩,⟨(endpointC h 37 0 19 1 (by decide)),⟨(endpointC h 37 0 47 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 7 0 (by decide)),⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩,⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891663950) (.fork (leaf 18322456660) (leaf 21543682132))) (.fork (leaf 24764907604) (.fork (leaf 30938923092) (leaf 21543698518)))) (.fork (.fork (leaf 18322751608) (.fork (leaf 20336017528) (leaf 21543977080))) (.fork (leaf 22483501176) (.fork (leaf 24765202552) (leaf 25704726648))))) :=
  ⟨⟨⟨(endpointC h 38 0 59 1 (by decide)),⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩,⟨(endpointC h 41 0 55 0 (by decide)),⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 7 0 (by decide)),⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩⟩,⟨(endpointC h 59 0 38 0 (by decide)),⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912686200) (.fork (leaf 28523298936) (leaf 28925952120))) (.fork (leaf 30670782584) (.fork (leaf 30939218040) (leaf 32281395320)))) (.fork (.fork (leaf 18322784380) (.fork (leaf 20336050300) (leaf 21544009852))) (.fork (.fork (leaf 24765235324) (leaf 26912718972)) (.fork (leaf 28523331708) (leaf 30939250812))))) :=
  ⟨⟨⟨(endpointC h 59 0 7 1 (by decide)),⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩⟩,⟨(endpointC h 59 0 35 1 (by decide)),⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 7 0 (by decide)),⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩,⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 37933755179011))) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4374789) (leaf 8246941245443))))) (.fork (.fork (.fork (leaf 21442020302851) (.fork (leaf 13745036271623) (leaf 13745036271621))) (.fork (leaf 653673446877058986332691415044) (.fork (leaf 4227337) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 24740152582149) (.fork (leaf 42334217707533) (leaf 42334217674757)))))) (.fork (.fork (.fork (.fork (leaf 25839664226311) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 4374799) (leaf 18143082831881)))) (.fork (.fork (leaf 44532435656719) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))) (.fork (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4342033) (.fork (leaf 46732801122309) (leaf 85214231765019)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4292891) (leaf 4342043))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870927)) (.fork (leaf 35736342749201) (leaf 35736342732817))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342700049) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (leaf 727958917284660587363893002246) (.fork (leaf 4210983) (leaf 32438747504683))) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4243755) (leaf 95111044505643))))) (.fork (.fork (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253)))) (.fork (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (leaf 4309293) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))))) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 4374831)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337))))) (.fork (.fork (.fork (leaf 63225610018867) (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028))) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 4243765) (leaf 767577834835439091427274276886)))) (.fork (.fork (leaf 767577834835439091427274276902) (.fork (leaf 35738356228151) (leaf 4210999))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 35737953542169) (leaf 772530199529254877038446444568)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374841) (.fork (leaf 32439015923739) (leaf 33539064504365))) (.fork (leaf 35738221977645) (.fork (leaf 33538661785629) (leaf 35738356244527)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 69823350956087) (leaf 69823350956079))) (.fork (leaf 70927023349823) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))))) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430859288579) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 51132995575877) (leaf 4342085)))) (.fork (.fork (leaf 4391237) (.fork (leaf 50033081294923) (leaf 58829174317131))) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 4211019) (leaf 4309323))))) (.fork (.fork (.fork (leaf 4342091) (.fork (leaf 4391243) (leaf 822053845287203943693542785036))) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053845287149898848545570828) (leaf 4243789)))) (.fork (.fork (leaf 4342093) (.fork (leaf 61028197556239) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879)) (.fork (leaf 4211023) (leaf 62127843434573))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523155985) (.fork (leaf 62127843434513) (leaf 62127843418129))) (.fork (leaf 48934106603603) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 51133398212635) (.fork (leaf 861672762837928402911926845468) (leaf 4325725))) (.fork (leaf 52232909938767) (.fork (leaf 69825364418639) (leaf 4366867))))) (.fork (.fork (.fork (leaf 124801751228515) (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834))) (.fork (leaf 4276579) (.fork (leaf 4391267) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 61029942616163) (leaf 891386950410702958152473182248))) (.fork (leaf 4276585) (.fork (leaf 4358505) (leaf 61030076801099)))))) (.fork (.fork (.fork (.fork (leaf 58830516477995) (.fork (leaf 62129722712109) (leaf 62129722662957))) (.fork (leaf 62129722466349) (.fork (leaf 69826572574827) (leaf 69826572574823)))) (.fork (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (leaf 69826438094895) (.fork (leaf 70927023743087) (leaf 911196409186092209084383756336))))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))) (.fork (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513))) (.fork (.fork (leaf 4391281) (leaf 69826975260727)) (.fork (leaf 69826975162455) (leaf 69826975031351))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 137997233119347) (leaf 137997233119339))) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 4268551)))) (.fork (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4235779) (leaf 4391295))) (.fork (leaf 70927023743041) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523))) (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4473221)))))) (.fork (.fork (.fork (.fork (leaf 91818415939715) (.fork (leaf 91818818592899) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)))) (.fork (.fork (leaf 4407687) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))) (.fork (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 88520954880137) (leaf 128106594902153)) (.fork (leaf 85221614641283) (leaf 85221748859011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 113811198713999) (leaf 113811198697607))) (.fork (leaf 113811198828687) (.fork (leaf 114912857825423) (leaf 131405532487823))))) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)))) (.fork (.fork (leaf 990414902064898750246649168008) (.fork (leaf 123709085196433) (leaf 4424081))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))))) (.fork (.fork (.fork (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 99516339658901) (leaf 99516071190661)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189))) (.fork (leaf 4440469) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118209782161559) (.fork (leaf 1005271996146404660473263865878) (leaf 101717107744919))) (.fork (leaf 4456855) (.fork (leaf 119307280490633) (leaf 1010224360840251973481186525208)))) (.fork (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)) (.fork (leaf 123709622067353) (leaf 4424089)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4489629) (leaf 105014032031895))) (.fork (leaf 123705863954585) (.fork (leaf 123705863938201) (leaf 123705863905425))))) (.fork (.fork (.fork (leaf 123708011454617) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))))) (.fork (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643)))) (.fork (.fork (leaf 129204361732267) (.fork (leaf 95119232770093) (leaf 95119232573485))) (.fork (.fork (leaf 97318390243373) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 130303738880045))) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)))) (.fork (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 97318524526761))) (.fork (leaf 97318524526737) (.fork (leaf 97318390276241) (leaf 132503030833321))))) (.fork (.fork (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756))) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 135802505322647))) (.fork (leaf 135801968320663) (.fork (leaf 1084492905179650891422031331382) (leaf 101717107974313)))))) (.fork (.fork (.fork (.fork (leaf 136901614297269) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (leaf 136901614297241) (.fork (leaf 101716973658265) (leaf 136901614280873)))) (.fork (.fork (leaf 136901614280857) (.fork (leaf 136901614182553) (leaf 138001528610971))) (.fork (leaf 139100906021037) (.fork (leaf 139100905971885) (leaf 105015911309487))))) (.fork (.fork (.fork (leaf 105015642808479) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 1119166712108040132263515553860))) (.fork (.fork (leaf 114912724066501) (leaf 119311307448517)) (.fork (leaf 4424133) (leaf 4473285)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 113812943986823))) (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)))) (.fork (.fork (leaf 119311441666247) (.fork (leaf 4407751) (leaf 1129071441495734758279226654792))) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289))) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 1134023806189564056888371396682))) (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 4407755) (leaf 4587979)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883411369896696709196) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4587981)))) (.fork (.fork (leaf 122609439695047) (.fork (leaf 131406606491851) (leaf 122609439694991))) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 123710025113807) (leaf 4407759))) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 123709085573265) (leaf 123709085556937))) (.fork (.fork (leaf 114912724066449) (leaf 123709085556881)) (.fork (leaf 123709085524113) (leaf 135804653068487))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 136903762026697) (leaf 136903762026649))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407790235) (.fork (leaf 123709890978005) (leaf 123709890977997)))) (.fork (.fork (leaf 139103322218715) (.fork (leaf 139103322218709) (leaf 139103322218701))) (.fork (leaf 139103322218653) (.fork (leaf 141304224555229) (leaf 123710025195727)))))) (.fork (.fork (.fork (.fork (leaf 123710025162959) (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630))) (.fork (leaf 4407775) (.fork (leaf 4587999) (leaf 1188499817268446144018875940960)))) (.fork (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))) (.fork (leaf 4563499) (.fork (leaf 127008962797667) (leaf 127008828317795)))) (.fork (.fork (leaf 127008828055651) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 128108474425541) (leaf 128108608643239)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 128108608430249))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 138004750229731))) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 135806129692899) (leaf 139104933028083))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 141304224751861) (leaf 136905775538359))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 1247920940039696207939779362936)))))) (.fork (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 139105067229403))))) (.fork (.fork (.fork (leaf 139105067229371) (.fork (leaf 139105067163867) (leaf 139105067163835))) (.fork (leaf 139105067245789) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4522493))) (.fork (.fork (leaf 4432411) (leaf 141304224751841)) (.fork (leaf 1267728283084220674327277207680) (leaf 4489729))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313))) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1318945))) (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1515577))))) (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))) (.fork (leaf 1630279) (.fork (leaf 1663051) (leaf 1679437)))) (.fork (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1810525))) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1957999))) (.fork (leaf 1974385) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 137998441078801))) (.fork (leaf 99516070404121) (.fork (leaf 138000991215671) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 13422911560)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912572540))) (.fork (.fork (leaf 9866182672) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336))) (.fork (leaf 117657408552976) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (leaf 13422977096) (.fork (leaf 16644202616) (leaf 16912638076))))) (.fork (.fork (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12215148598) (.fork (leaf 13423108168) (leaf 16643981347)))) (.fork (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677491246))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286)))))) (.fork (.fork (.fork (.fork (leaf 117659421818926) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (leaf 100067638165556) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 136351656640566))) (.fork (leaf 138550679928886) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13825065027) (.fork (leaf 16643981379) (leaf 112163608428616))) (.fork (.fork (leaf 113263120072776) (leaf 117661166649416)) (.fork (leaf 136352864600136) (leaf 138551887888456))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113263388508236) (.fork (leaf 136353133035596) (leaf 138552156323916))) (.fork (leaf 136353267253326) (.fork (leaf 138552290541646) (leaf 136353804124246)))) (.fork (.fork (leaf 138555109113976) (.fork (leaf 2236427) (leaf 2236555))) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 3022859))))) (.fork (.fork (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3481611))) (.fork (leaf 3481739) (.fork (leaf 3580043) (leaf 3743883)))) (.fork (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 3940491))) (.fork (leaf 4137099) (.fork (leaf 20335165456) (leaf 21543125008)))))) (.fork (.fork (.fork (.fork (leaf 24764350480) (.fork (leaf 25703874576) (leaf 28522446864))) (.fork (leaf 30938365968) (.fork (leaf 32280543248) (leaf 33891155984)))) (.fork (.fork (leaf 2629779) (.fork (leaf 3350675) (leaf 3580051))) (.fork (leaf 3596435) (.fork (leaf 2236579) (leaf 2465827))))) (.fork (.fork (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 3022883))) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481635)))) (.fork (.fork (leaf 3481763) (.fork (leaf 3580067) (leaf 3743907))) (.fork (.fork (leaf 3776547) (leaf 3776675)) (.fork (leaf 3940515) (leaf 4137123)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18322145326) (.fork (leaf 21543370798) (leaf 22348677166))) (.fork (leaf 23019765806) (.fork (leaf 24764596270) (leaf 26912079918)))) (.fork (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 30670176302))) (.fork (leaf 30938611758) (.fork (leaf 31072829486) (leaf 33891401774))))) (.fork (.fork (.fork (leaf 21543419956) (.fork (leaf 22348726324) (leaf 24764645428))) (.fork (leaf 26912129076) (.fork (leaf 27448999988) (leaf 28522741812)))) (.fork (.fork (leaf 28925394996) (.fork (leaf 30670225460) (leaf 30938660916))) (.fork (leaf 31072878644) (.fork (leaf 32280838196) (leaf 33891450932)))))) (.fork (.fork (.fork (.fork (leaf 24764661814) (.fork (leaf 26912145462) (leaf 28522758198))) (.fork (leaf 30670241846) (.fork (leaf 30938677302) (leaf 32280854582)))) (.fork (.fork (leaf 33891467318) (.fork (leaf 2236611) (leaf 2629699))) (.fork (leaf 2629827) (.fork (leaf 2728003) (leaf 3022915))))) (.fork (.fork (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3350723))) (.fork (leaf 3481667) (.fork (leaf 3481795) (leaf 3580099)))) (.fork (.fork (leaf 3743939) (.fork (leaf 3776579) (leaf 3776707))) (.fork (.fork (leaf 3940547) (leaf 4137155)) (.fork (leaf 18322358344) (leaf 21543583816))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24764809288) (.fork (leaf 25704333384) (leaf 26912292936))) (.fork (leaf 28522905672) (.fork (leaf 28925558856) (leaf 30938824776)))) (.fork (.fork (leaf 32281002056) (.fork (leaf 33891614792) (leaf 34160050248))) (.fork (leaf 20335657036) (.fork (leaf 21543616588) (leaf 24764842060))))) (.fork (.fork (.fork (leaf 25704366156) (.fork (leaf 26912325708) (leaf 27449196620))) (.fork (leaf 28522938444) (.fork (leaf 32281034828) (leaf 33891647564)))) (.fork (.fork (leaf 18322407502) (.fork (leaf 20335673422) (leaf 21543632974))) (.fork (.fork (leaf 24764858446) (leaf 26912342094)) (.fork (leaf 28522954830) (leaf 30938873934)))))) (.fork (.fork (.fork (.fork (leaf 33891663950) (.fork (leaf 18322456660) (leaf 21543682132))) (.fork (leaf 24764907604) (.fork (leaf 30938923092) (leaf 21543698518)))) (.fork (.fork (leaf 18322751608) (.fork (leaf 20336017528) (leaf 21543977080))) (.fork (leaf 22483501176) (.fork (leaf 24765202552) (leaf 25704726648))))) (.fork (.fork (.fork (leaf 26912686200) (.fork (leaf 28523298936) (leaf 28925952120))) (.fork (leaf 30670782584) (.fork (leaf 30939218040) (leaf 32281395320)))) (.fork (.fork (leaf 18322784380) (.fork (leaf 20336050300) (leaf 21544009852))) (.fork (.fork (leaf 24765235324) (leaf 26912718972)) (.fork (leaf 28523331708) (leaf 30939250812)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [513829190448619188720340996,304679413863248780078780421,200727545178449032575217684647669960722,334986226631124635566015799560618381340,1644360053834124851059899494347431228936221,13470597561010530488816491844017154292746227742,38944762046103104174287087970193441,22068687851214777970012097658523685,43567269502090665129625028923592743,4753999269073820604872522731561,334986226631124635566015735788138663979,145237708844,281815159004971260743622292214492958767,3644650234838908665822849798192,24989711405599679413259709092335666,147387617331,146314006583,139865002040,149533528121,136650199099,146311647293,334985983202574757716887362800646361150,281811264772426257750606996552715341888,3644632100508856551023087980611,1287211731688800043706501192404475069912759643485245509,42918648374063510722972253082226759,3288099320137791868688260272200,3288099321908733349556975439945,3268289863133344097525284802634,304675872088281061843701835,1045470398483157349914559864279439204421709,47375869029320258097230,3169281252668872079474821173340,265862476112590165051119559366939250790,3169205088866370713557492830361,34401264525765547754731697400451254,265862476172014914599720371987679809720,2308641084901010426155525582032168899842242,751328401830199965595201289394025873053751355124289732,43242750948432238402841872903016648,265862475835286759219624245176182509780,2341300877963929563555027474510490168103125,38944454997077333360948870497734875,2911758289621937579575088451804,180786691213871151963536491380830638301,289791500822561956476607493682885169374,337644439194159096572332202881644892385,34887794776707811614253449079099619,904032306555553959086944797447808493758212629883982056,281815565128544398711162796566763540716,29856974723800339286011030179057904,503901362224006735630085385709048246848731944826920637918730319892593975398642,206045106198739534249954757431967027444,34400779250852148744550678072135926,496664356646674473416112199146005252607902570785318102666264220892099404796152,265862475865002157194043504385235357955,38944454997077333451023074685096196,206045106109543777467506061348937240840,43486615319706200879726026239840524,495759731273048693008059074650812135612377177609182265974398807657106493575441,499378234061714824115045667932333632732791864629983533600631857157353778876690,45110475893359959425771834543509779,45434994447018386152554990564086036,138791063829,138791325974,138790801687,138791981336,138792112409,41944676733798531495709248820711706,139865788699,5159862238438462143571863867676,145238495517,145237446942,145238626592,145238757665,145239281954,489427351069342211202139012582962258367073196743715567413798121891604834193699,146310598948,146312433957,493045853858008342309125605864483755487487883764516835040031171391852119494950,140940448039,142013206824,142014452009,143085048106,143086752043,143086948652,143087014189,43242988661935772078342186262139182,144158724401,144160100658,144160362803,147384471860,147384996149,147386044726,147385913655,148457951545,148458737978,148459786555,500282859435340604523098792427526749728317257806119370292497270392346690097468,149531955517,149531693374,149534314815,150605435200,150606221633,507519865012672866737071978990569743969146631847721905544963369392841260699970,43567923175537542188611362084786499,8762595218031459531729811590746436,44542112777886345611356556604084549,43893095480028267547037878207058246,44461220852975272587126889360789831,25963197756440607443559670334099784,365493630800178260127745863909108093059820276755131323180971410569839590674761,367302882221474563357504448742930873163681083571937957440955914716370099933514,37159692081219339868212979138924876,3169281252668908119266956415309,3169281252668872081673844429134,5070913132336882697309108834640,3644650234838872628229737812305,2674044787859293618926168248658,4753961791930654664802058637651,4753999269073784576075503767892,29856974740725743914825768683082069,3307908780684086572792720855382,3565412399737351657696087249239,4575694797429831507103957061976,4575714142308998702820923478361,4753999269073820613670764810589,4753999269073820613670763237726,4575714142308998702820921643359,4575714142308998702819847901536,3446574990340905884941785370978,4734189810298395324043813130595,3090043417567351111140193866084,3169281252668908119269104423269,3644650234838908665829293298022,3644650234838908665829292249447,3307908780684086572792722690408,4555904683533645479586786840937,4496476307207549781085215986026,4476666848432160529054062219627,3644649025913053013600563106156,26936159182022499016046890506031469,29856974740725743464459209144701294,34401264525766285732600836907077999,244597423605431251003163463579737821552,175400714450346771851381695739424308123924785664369,265862475865004575045682733644121641331,281815240302981611722361493741374804340,29856964820279139505146324918505846,38944454997077481061004461380473207,38944771949623418457329287430148473,368207507649026819118088137651992104833181181546873101934990963633320776601978,489427351163736580936510679774073075486219826798423720495413151567084720132480,4009388859960078360698014536059060729328490243460080635595299794266927300582216065,18057492934919526360006587175960367419847341084540365446037320486884080441448108171749414621417860,265862395022569459364706811967606886791,36997413005813602061590891610771849,37484250257423127868046414793085322,265863855375867962913309200399693517195,244591987919657472651178308204752179596,38944762012251852933385782236811661,212690516020836410021178806148493480335,4061289051753226071192241038142168326392495149542922441825257421545781694758818193,37484091789007808107531414598554002,3288235946907562949865550254484,2341280274929994897358997897899396608463253,3644650234838800511252675727768,265862394982955378107502585576793051545,10544838505996790911257796658915108377841251429427411423643,112906035530573595938742206989552531153713427222786225803173143407376582983253025155879326,114398005202738630917464153860183492163359012439258348937870139514251287648695347951604127,113403358863331448740005051854284570765938015383914249992990150662577328797663220483920289,25962752021863695313050305719439778,38944762046106646003185838929744291,281815159004980933183323050757386932644,8141604095638547892120304075643675190909192072249525735850,3211666673355196804509224523548354820213674412,507519865012672866737071978990570056201360805829375410996357420863186210820526,334986226631124635565961729976810869167,22068687921332918247471179847045552,265862475865002155865607695309296112050,36997412994932088985341109347815860,3288099320875715681430851162549,43486476661956663344217073532375478,32453885830526723783090145503744440,337644682622694467902191211262225813946,281816538684205374434173162794622652860,34238985495089327422093531833012669,37159860451945310204367207345000895,500282859435340604523098792427527061960531431787772875743891321862691640218049,281815159004974888111430989679873495492,38944732330706457938591391767597509,303084186616800300898129499820508058054,372204042546194121397460360335843201480,40891843652660117640549271938535882,281815159173344405303593612030386639307,303082807254484882779267842521732223437,253903155390880393044860577660962050510,334986226631124635566177929147203719631,40891873363221060705815666282467794,37321971167507623768772758745551315,29856826164950110498593756398719444,16414829489969283978913743081716961676645405142,18324621684712125690472462156245521448596794208613200052166933775528736250888564318642828362551767,10074067360963426812549625146843888875280515201744404416619666227207597988477699194013172092544491117461377497,14808299225092788278620647887978696838375117275,5716005690453829319751669583890992020991286702870328944601574228398559,200727545010072261828227523482348884449,13470597561009151245369914159803558368532533731,25962128096456232452716146101064164,60627973223471005055677758684815094314481867609738401782038957458881679846,99062616551,446096283949101959950209514,489427351069342211202139012582962570599287370725369072865192173361949784314348,289791500574969112473386983034631885294,134472424053356800607020791140520260550672199455218,4061263718588882309444938960722035539600977636431943160797868003793162585375150580,2765985240045132897769147393483157471629813,2308629782487614741473922008970908514128375,25962128096455789640779783964758521,121319087369427989526499044688662689905019254313467,18324491314410004600463809400676368243938249411616639296254476987283741855367692927549680729199103]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 122279570642592846710444417671248436179209438302876569201521412581389085169088839157674997967301734006123373752318576175035505506150993777076563465931871728555099748986066551690906900198431712126035734431077684841058394781788159695622986105235319731396497858644564210211992501838309712896105027875008928096401111191820298808041445651901267621085226602032282028623554200504606113128854829819610864971222657378546613954861185538382797457811437890731638042026949192619512207561375063111115789691377640883362685337842264595155220503987569792127597911442754988661316771841220087921551132579857423830371377383429972969328265098339627068100515744483828390169158165379573692558314764328949715330453789428587651097403838564867337236928270994433357247566213321484856667395873075734165105513589498569568044878544004289410069338171117421825576971475795150997371172140134417120472464711671449091452115716695303612228878511535710136112068160095473356340430518607667301717907581352222340279688705174702218627832186462136869466295916528875951982442471204391080516677638447095455244642346375203144926508411310176873683729044865257313219326869583745956649880144561141339017035628828066692827864000805090033694644061927499122989533321973221332605238822219995074071374501666184030374931154176613178284083513108351033796107315659379877911895059258704679800396197732145559604366586091595726944233036769635931178280797752520580691113549536672880414220732239234771666462664095245012879737424403477618307452385090727409181405552969903967610030138630508736100360880071444959771909488205901624599459976095887434386018424111201304176171490338489348941526552760660036896708508046877630954256657786295901884219893069561220751373762704009577152171584744213907431073918960677029589719971243390928378650093036059093103743904577252616250918542234144177356596595206779667433426839017868253395961953160073281917516542712528416576922105355836021315835526393862731178242368102361591620659526991391099579097847289914294995777642673419055038270782946995455897475573930364781326266070083812276334710717775925519011826998333615339270436429067173402685324542187258694551220049906672014981791600075420915192576597173524518297049072269498551316107452214822438635382397472299736687100144130902595069053491279761631162411213414987500900460165271874530611306689324568340603548112553952065216915431593014540103464721678280883208101639186417019905835879861632138856205175760422611511668874579609993197016905284643988396363200148726480581957673658220854352825901396106454479324040850654566460129881354348643536089437288003830999533997481192620797297627088079335708067049328074211864376625760932406842187279510831142112472174112551739749297472239558005916360313400227514241923517052106810729283456117131126346465514753870247138225204370035061572692692448468548401781519188505925742851994465118232019500294907552120820737520366637928828420799930934533107911286793763254673710303872172959204771861534848864528094613562898763023505771966398560212938004390736705893703488392314268012379034918842238599947669431399532738334660713444448401838888763602433527811852964225780515324274567689450627776030122385964520215386905361013233113622181596407806598855644233302249835844121577294242238603061838396196303985070072547325557561999292475702327029977510603636990051340767938432087208578403772507966687816824324690148935160077172677145387752628889706772244046958636648412563823228446575435801529516996690301935781880981551854996270819351558760249244800106407318302005994819768519925342839813187900378201686414323682307301009522104004602112891275793473579807750618940624829378682290628542596236377087870689738658232215844484917417452401218760316932707935680471378722452647633688618720651054674389435225246414804074500339650919387166971996295539986704798425548770138837514002277054387546169458130111718402988002512504557067921477567334099101965195488972915494634003696169920763716024644240336119038419585295557286286633132909510918252070784538946352551839091008801990628285243290053146966099430)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [507519865107067236471443646181680561088293261902430058626578399068321146638849,200727545634048443732645679314963468805,265862394982954168886535065768265519622,25962752096817538850997489246409224,27098388731365660535821866189132302,10544838494668279926678850064167302132531156920257446416915,281816538377193826839723596556755276311,3644650234838872628229469377049,697754600885477211883748728502318361967122274891102690549785203233,25962742176372263093350481607528995,29856964820279139559226904380084772,40891843652658051298895665718628903,180789044280397931634582743388680098346,25962742176372263093370273354125867,25962752096817538760938691644265009,61953108522054793302865231810372283201352480532395116000630162109851144755,2308629782568744379888528690664498496016954,281816538684202956582497904731738083900,162184233775764140360870569237741703747,25962752021862366931282220647486021,2308629783948037364619671061099467362275910,2308629782568754283408842757536114598482503,4061289051753118231405572435582989658332147071020227893247567259255857280317821514,111910721228257995001837241092095717305965867949667074482516592916859019895855149376508491,2901971893276794588750624522022908462207564,281815158975264327168581900466495165008,303082807343626237014372203119809663607,289792230989302851790598324310127547001,27748455833809861944499745350947453,281811021314183953288591506789509632638,34401264523347253393620483181908608,40891843652658051479035252766937730,2308629783948027463517798767140080752792206,30994037522090575153807239197201108,271182714549567412066698020513477563094,265862394705648344612942549387177366234,265862475835275876673440246468148990725,271180036974392908297564157524103140102,212690516010915964745421159140854600456,2308629781919687460694900454526919250285321,10544838510016188251533900306310942291436749129148376814346,4753995645838190659735691203339,281815159173344404860799685675424420620,18423931273075751146755429730939428112694292078529653633674059532420559582707032199873714919478032,29856974740725743986883362989511443,271182714648602611815201425556213863190,22068687892318255800852101250421531,4536115777825355249546074100509,54455112777958980424478,21905774902143333542426947486847776,23853123972656866553195402505589537,36835133924361464179372770690437922,3288105366537777359709937373989,3644649025912980896623501021990,3644632100508784434046025896745,3169280050826692261144004301610,32453915507237153225034192329904939,5427395123654208079483262866221,5358043881839388128300522246958,5318272621038750063339484910384,40891843652658051479105629832614706,34400779244806634040597222914265907,29856974740725743968868964479963956,24502874146737336648951355551454005,40891873363220764783220973956240182,281816538684205374286563181407927276343,4575714142308980675212971578168,265862475855098636879760462186579235641,265863855375866753692341680591165985594,114398126849286756464169435385184289177450320600808340483611750226018894279352143081542459,2003795266946496588842850655980383863051069,2204283805532168745117991585144709392224938736175103896131864641216305792937811097974952170302,993848156205877428237179536917616913653569662451258175,279012421642940545508637653758336422343696721220087802778535639637927788996623323798704961,719130690924315381534714588124511957321025057182241413452837327684,699384636236460909028854957933823751261232226794638455092654019397,26773830569670458164952863059579719,8762981469831269181649889574097736,42269591506855611425834572349281097,1682431035199206166668820226956688958411595313475845996218375583511990766759482186,150108392229569446899317531119424012132613847078682705968742858952759331376068805727515280640253891404,32844913552555967471003771543904367647406214177301184597331575305651568409197518689103,43893095500582367861899587016168272,3644649025912530536666133599061,388070205934956382462776152,25962128096456084878763556424651609,18057492934919526411890490294781065410552688848664787813769046302655982280926961156371239692145501,271180036964489387983281088936362644318,5279133646005376947520297603938,2285823443060273389860715348477493281732978121034998723197746973895845447373833103445413073763,244591987919674398055284643804702348133,99063206765,303084186547469613035870263197219165060,6214685710135157007346567332769404509838099658409194191507404459611027,280487148409389781160110863483735741332,758622800300024326546433908398908017515242577193637755815110022054,418003356934534675089247635236190323015916175011727483033827414967,334986226631124635565961692585094026168,229280098016811312112195909197936485697121816501625118301193481942373485326525570412188606,3557364593600936112696316814429565179904563094689409802767900686562529558408729535,418003357817365853840001945597563003972318439812269767237253206976,418003358111640915550491650672483406943626638438558742894681002945,418008982492881522942579441853093773043430059795884797189051126722,418003357817264085095776015432163780965709440580087566851965719491,418008982787132639410243117414602326842439034841179730047694803908,418003357817347894907882423462504117093094022126524235138165117893,37159692092101738279995128829875142,304667607748874417678488519,418003356934534676551106084490269731189865579220372876473855644616,3409148908137696654129234709019215528614709695131868853333168350450730701753160649,36672854840491326939714692990800842,3424283505632677831111767120608605802066717699848297714964236103586763,3424290092471819400264712677456765091562324478100844694209674058404812,459577906268595040484986292553672923871577422422597512679657634355142834000845,1955783321391538603995743182571528876106892316297530888763910404730804463898059447363024720846,2964507284251452393092842301644717504987505801112454897995660454111612416755504079,434248386747932118919013761281435836438822915021683446059425027275949589402576,361878330597091248774539556318417850162060197802935052754535281657218326860753,113403480376483468098813305151849226512773905597497137522593454440159283558135202055623634,3409148908137696654129234684499286874760449849773221273820313514594872388775842771,3379506134728601316272689449620290956977536424824914595111009497396353761847546836,496667559474904634116826306967097088228862432048776476023036453054683899237333,3379506132851231935322780056307901648490658290034700679830562671686244540200784854,8459141923287144591691158166693674395722631513680235861270160293135509457760652580536504379322977796722103255,38944732330706458010655569989899224,102821303257,434248386747932118919185400782012503736970127494120175864622559229306738054106,281815159004974887521045105129060307932,1878260076215815573873606909725144373497359561680996726677876565851583474084790718775988327406,1481004571746467187767210688394810408145903,2902234423838251931440130062349815307670515,281811021304280432974074240026029593588,36997413005813602061590875504645109,1644360053834124851057833404948181504201718,37403932655677493932873854142026743,126054475559478211890629479359506600542743561504833033202741099345961026469688145905270338274401457151]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 18247237333765972864782961944964487474764190956971685701347340923985391808995206023093491805384077506007886076403142863225796277654453542271222959910329628053789120538883510086034013276987328539870721094775894755558957781415033781286438848075000774887017879531122049102968469106862347047720538147105522916496791682855355470552148328518702794349914010069674818542376088620799507692526664524165173967567259195758637963466396529913789611641499759519796992595522567195748685624241367275553859464350204264153503629607118884076059642454830477951661878583796433604560322443818291716121667287609968405290912101141358302354449297432343999544811432805582625169398404107360991504620094208114794206052463361478861260182816726919531886079303341151545466107152452813067069838690492573798342405917177377017436098329353535798037572494254406945483944021866929043507773954446442745258600684159779912511717405452895740845086257087154547396044515358396932515403862257281491265349927828805980143039326121163821526833473962823022014291797587539393785036841074886402826017566512381572828213999032518074436065119695590530642962560463209546381288341153912599269433103218166041629646580066027685589963480464152676235190461248444671192718679334658350019182048598175016067888956146522560723706479249287761443446711707293114195698649451152865920221986266612201172392358472237322990597750198424192543971767506128730424647054506280389310638639771598148303824282902182481576328250301575199619406978277276786679820681814212629479795459936661451124650164294878182219623582837074189234382728577316145292024954666226627904100137274374984125435071028579697355631972722594495431954562618032548472861361319689487769221257296019586182888316095228242558841890602837190380328661430410443980496729884176712657265420961375684068201678953495670775125165420772660786780377879206958164350800415230429659710820274502146482238269708172455777507942803947780798026433396225158617323366819069423659914656928371746953211162199888953973604343126093519409493520083151685200905012388040868244397553787963984303247904353090574301071120672374417154244505986207121816883389750331633944452989612532289806323156447422491408565573017335842689597692570350016699952376021467817429098273607174354629635751918357130187882674849513495171510703912584506439345773277891700481903384993849894751818679612596659937229833489712065957098799230916626148322679575557366017284578516704515623143853460492228576587040614428471559283781544128605892571709422961574986926675323558821483791637820751503808531578621975342054375867863927094582585211521427753321006206100365455884354383753204532803575241139640354609969210583769743020416993036010268764894488901059685498114798227632375933644435450436390078873756833061988588635364355193355949537419886316638088044618999987922162389798393137746000034627458682919575940396349006358489488748561766483713921678598729694418072010540199569520538814018413398138291504794767482927925010929591764857193478273662653277805276541400812876794505649215213996875526874116748367239814413826992076762393080519268073389947607977744271149434594712772290987761285383754069782944628511031688409102470788483466842303372560017909645357982679922397157855086515826844435574734129232682139980446515008996858487309119514272578289061195169958941585914782175534088040246304690470239360671527411486750919926406137857428088851484946016818562285200704588819447309573788286787567933250551125282284860859498696388478306835841288535536041563441606319314304947003561236267413509143862181284395622364090112773013636191793373983919064330)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [36997412991305459100454209546621959,37484250257423127850018807111455753,66696020751470984332238641286424865389959195665997090630243339,4009388860512474187934597570131890534953978966147568906240944854118499722783527949,271180036964486970131641859677476361244,43243523518530599723453031593022523,116933601584033243986783606734005638168190645179460,212690516010915964745403122748622672965,265863855375867962913309200400767259730,25962742118342052648240021454492848,38782482954979412107138570753348925,138253991913213185178547718289151759695,568959695986539161978428650382925314293515331158109359432002022406184573917907334925181857679796613518672,568959695986539161978428642972231603105278822643495530149359428697688724518393959192968861613412585674065,591068275184776630186637518436448695892866006688847205496692718863681262213135086050252309800772170628866201457104210,3557364593600558663568743961852580115223099383078200505658102769302370193646032212,446097317110909466358945112,5546274849882225553863759467867,334986226631124637189058998297473848670,2308629782568823608051042648757317378774369,2236780894667104339712513907876359858425050893759874107585805552337580598263081104456822461796,18824324472458768444223765541557607,2285669758220615501456649692864187653047582422108245728957981923838277420999076268835062682987,496664356741068843150483866337116069727049200840026255747879250567579290735981,251163656166746928109659518128730613013951715722557862734618459607524279115629060076868986,1211826587287717817711243741905090685221861213437477260695911475637351758026840083411053390687722043348347,38944454997077333360948881503819132,18824324433768419273541641257096575,1034927182013516182665134386157787430307273159739726852725359693541166877107860221392784037249,1121690325927729067881285032815872747017603,303081509101040876746742897576557942148,2204283806564211600446394434974941272590665029906354594981720483010229145566583812511365338502,229802426671069721932329313209349863936985058475662108046609005181839361709448,38944762041267400769710189517477259,27098557114181036624049580313974157,2236876381153520522498286729639232776377082127807266408762822483754517274176323288009108886927,45948918085146557672718927506844730486121454449080777822666752814123447189074707345192965573663928491294284135616568353887647,153396177017969316310716331115122248808839888773883606698344746129145078051246614433349966838671611296,37484121499568750956658012177536417,92451085617348904024029917646300729001024769758627,244591987909753951450911032740913124772,1372155427945475073749584751519938380338598,1556478516292340703362753678514154066704513289881391115617371163759696318657913276140722918824,47371563053654512604585,434248386370445142331131889598146966543348817597256786057360357416455044863403,1350377356462535007252225498185788515980717,213357807742454971205278007102643148208,281816538377193826692149643967078864306,253903155390880393044392170314366686644,253903155390880393044392170315171993013,1731606914072378329279734819188472846614223689833010869624160333733970571408321955811869070783,1229744545225070989685891792276348455086402351781032602487000021893908627115762859558008284915880250578369,33103031854804450847416890883315138,18418567331989838239479334831396300,11240697266397677963499833926805984793831445967,1121686338243731792687061695599641170056657,3149754725265942016117950292239179680051553673899571911173539075368880963434485209,8367251909734142051124757799573103273685199020032504207089193528988514104990300652455915610895125113017210331,2308629782487594929596852078492262933468636,4660908870542760087414157402865039721769300435876781248882308885255363334836640496810461625921834449980626399,68547646851935589606470754124350387577758895657515143030884155851743432606518715549520123601412402042804362286561,522114764653055859401095576170053075590251364214701968950865614917625463146677871080739394460836371568318297933092327,63437848014499001583216307081176729307035112973878958256566749336016274207103362840082717380252538356,11988288866604617226488833076906907598451454061326410222257582607878895491599418257717834416539151933487774308152311732122057145396616516659635656191]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 132553793125316200207219971006482146610267715077744064061021918831505060545461312256544867986191534647575466026845263700012397937904642356655886735259564948733791879609298906307860403410710364343929177234515037711444356990806013853532065171231400408506603218826366655533917137915940976529879706918424584974149549024818372223922251919729479096919746802081642017401915576462471859658660834935360555045226870504770960464809748167857995518808441011998171315477825539665229408781553527336346982918638303193986897872089034888665838272275565856775613635612962024408840393742677545617917990956873324892140034015247377175267298641198517798714519025970547537596131358942424622529285654746850063276651780439570075379542295781492440525578752253052047694394298728260139701875297884875632496821785171029784495562670229717305674303670217609968241767820651417922874977723141676531165548095925977210051567233266063192213393660012940579733715860067078773917600276381338209086064666946559642590477498039757913366150367700879069589037250899439931501770923057128053035835817213329912728962750057674875305068331720178461788250787241639247534419418900985579845392509988061626112896089013853809707217371792157174456191896878286023108853193038897780482187825374090020562534967923824238038100553440988349998969429072399971475159772582138514719261275505914248473573810372974238341698235338541097568305726679955660907609512085405549557398905085340082713632514113299290747246219187699383338877151620617529154120436046199076542034228294957370877418492240862924657457037663676054950791484924575875431512580476034865532198647773358008190039510768544236273455500990835625063600233065314824199769803955468511779248496253198932372363762860489206153903167045015369161021409802351570412229528096215591710328887036455405773460156019860329017892920576956226907052154977286959834225276324627659159618254415031662175102316902873930505208566721632685434042330202033538129658293371373435281498209964699847446286483868248591462635938773306648764294981323659509126255987118456883673688244323108190838580614568433003394366649707223771678212875439482941146871478590020720035577910551008757059473900342183396155136144418201398330869415342017670920812101552072889963327715328480074192653502735235773180946097253982732094848818795823478214456621133123318592806409724443576566709496019867194433343815398798183084127376058749016907456225365218967437931369903534486271502580795716692233912984600672424775514803499767596712911733302921015487644835990910491858066934846918342115123625542531791386903715164148986983397464414625550697797210215015838646763109309328394567478271546343978724085932260606395854673307051969513491797234675602894592587337527443610162929785874382901562355174419021993069115881919510641669248658170025944777573150530672260897871312751997945648678842064517423457473288465870345121565414886830349781480757791792643773356555139882143987187681034246651989367715983771203207356770433583961320057905611069230819771533537045215503275177643168337191291280404944681604068673495086954710507339524574298659022423186412863109122829948512552150258647223797616151731789707191983277484)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [25802738826377453372699060352440178116236135887677551004492768059244110992662648854025,4157602734183950930626853999429359919441023902354795106143495664086980520962332170,33103031852386599208192030580413964,28052094476915816170835901322106299994988559981603767039819544034185582094,154929522197328192671613944101816335402403345208847,281815158995067740428888890052562916880,135573837484,11240523041157468283663299280961934379961030376,8478221253777267346896533941835664870053731392809479031095447462007262840757437051282629377234815,8807603649199657131612469669775883686549039716639389069785045062196385660348459334958036815571408685019273202,568964071289081647681777421926270970506059105121937782150584906815997213953957964462613241185631136225276,73926555575239263771456396495263339040089973005621654026950655]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1575404838999467421646908992993339711428340900716584128432791666482492010454681140303855908592714902329880367125588036578018751128710784163301268705850817211204457577921441221574981136967527014814598693577419995278176918667789825700390817926256583075173177396749832047238961396606679257265243463749854994930673105646928619196228497358697827204411363031161481661753215353444381251129525138702785548318924261973795601915596891983025710371508852818669712550598700357425618151790451452710528059284465231884529997315282508294529149044325128069688917766724808447307199073290127686657149625905050797561145224899504604485485440057694722383619991217062952900642144434514937982456092562434923072371376211645962560543009734337630295498043243451503314167402852184372065315823260386926836599659843956472798316767367662444646635626049239117512141648051253540618026474280950715378853414894013426531495489753240021292179714350695236785333634437777676515228346597851042189166764828110870255884950912684346723260594317319585795319508900092295458181685215343709532370173620643454019707816128052283938837967717594734016040030728842850483273291069965562159336694982358581468874498174191605196558784930090519621344770650913799006056118866820924555253842247314761181867200324434370873780526649026178768292866112123883664517811178246383864672145277293132206465123925711493132742286547642984292130858690931646138430042395091971673808352163775241129964098915339760486480803280004168380612567159293063297711086541033225153018530610945525182275843290730630906480324669387839294729491832976336193264979826675074931127344770863039495152176290431725215675098964517486818473093607075185277251368624432338449178220885859299843375694331385776054077956352573745110953543934437513105531834793970230005867319849583177628673659634508279595166189787364068448357393483316963526534283189063879352005112439753122571375056065216191074317359789650300032821840666132314515895012484559630349802942874677531467335137667132750034002807427126533520665165187364507801810851983006994395900146629851764917383464106193733993966694845523225498488050875723084487632204572905752796166351250945921136164711393746483988289108740708658104711944843203207120274210729004889880694621433179708968078857541628976996123163830378844949604825135833966785289485436663681335672801336794858016322887520497261398770222996925455877956734875718259617163589250980081618943726372415857487315079939490841097121600119063053487225711661672381091905423134645326005556102918511599012106226855783211008599404804955866567168937042142290482779626515560971614985175433477097235636279764940436939647909595505701375433627603775722931942972607568270140170114978463604260889632162253714526001146516479856423236675207110144512992869244725008553344644064346668486773250466508667740756897872864630444)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [8478221253777267346896533941754781734623987120606723566098292511964416131877252290952128274470977,388068877769407265973049411,34401432907372293261343948778248262,47375436578187881748552,281815159004973679185611436624155252812,281815159173340778526134768148231231565,2901987845311006421903693513874058344994894,2416733410593332912086616512594,18824324472457735318339504377698387,434248607617255696236418937650254237932476743240916168550570540224843500230742,2060145019191591904061881325659,273044542820872537726162442494680500935420229332878616649902683748455125005132050011002972,136925250427841938644420574668698064994,26936109643867417779956117622102116,3288235946022209299714379651176,18824324424095979590810715439765618,945297599054858112084445727230258405190759979578326509357998708989416713400447031865596713090,3032740026607299662645610606724905901496456,1069699889406013868998261840024,138253991962742876746082888319190014107,61523703130825788023639770995934965998488421234344433892965242598744368186472335388798073082062575785,25962742118342347886217193354467499,334986226591504508646497609736894814381,69453588510943372466649528236058863027184183687551175839641649828013705753756886198165581482116094187,289791906777763158809924318839562705139,285803086440666001731105780169392462070,4753999269073784576075235334395,33103358709663842742498945082857734,2662075671438530396264299649998236552515138882018931113006320016572618479796456930772742417300779056484681963969583770971214371199242,121319354978374359577964099074269142554329829447995,1034939616672985752486083870478508440658962259427581802997714380814922727841584016022665533785,27098388727738292781167619959363930,334986226631124635123293915403310078307,18191468797050924346821521941044717559562149546311520796639674510565876930123962631374341232040293,2177973983284185192088931761632634967267687,591098640592769129516126317733353651921169163825351391279973128147403625729590113811968418956129828769712988288555374,34401432941222511394496344577284466,2308641082385991635302718449500093135722869,993848156205877428237341806108847068824440280237316472,29856974740725743986936139547646329,3644632099622890358545768159610,279024077708196800362380248806092432033901173481622611088212686178016824656909086695365045,38944732330706458010653372845955518,8478221253777267139393489979677336967183340475722111636054701307914544447851227863825198178474433,26936159162678652884494110924380610,877076629774086410166747934271788569830662515753605264844727097795,1128900803646213898560856861910712960986330892091751422879546035059686729855590524508689794942353585314247,18198763916503880535684250723698779866188749256,69453588600582905108025831443392832990787394158978595881488539455953506821107647800999496397480892873,8478221253777267495110408165519511876794847931727245618283872883984338102382959821080934213589450,33103120987695172142699989531630028,34400779243598298606864944455752141,60127351070435823495403787451923823378124902450608875803380860905810765543900663050299622902417712713643180792270,7339764534965310485278782647939919845962512491367295834335179551988516919171870483845325092412213246778513871,4991221952191477257371895494938872712343738295689230655744570126952604864898790048129201259381529174293453264,40888090232352581692390567894539245259519904118286177531859518479995828283458925471089415794639693336894496676305,826535263452120697068102112999669455371322354404762793916618538368756960051691193748966664879052119185874,6770976878199772750381892509693292178401872727283816807764939066316857016743454259191535656595002102906984915,492563259969010266074347839030365658478836082563081566886709621882773647430952187500172521009823180731545384703334868,334955235183432349224063532192065497165987054537000366340993175388126190450459275275892395611743617154297709201562070,60127351070435823495403788446813196509993153079360691158808483153004183751747031346336945540791050474614031489495,60127351070435823495399714374860527537820616187985517907043701422259006848428316415943219514057157381065013303768,60127351070435823495399727305386120648954448488996923008182106151164488690118150509811727835159384966794122992089,7339764534965310485278285324703510059320357120637680914743521390922503849355883554747582992350259756843243994,27745459603414571218367050540142911251895734650259431104247758018861079017848915106267,60127351070435823495273417149438416268603721845662607273292456604695833312347355049455054574492818009496454535644,40891843652657018029021565099448797,60127351070435823495403804361156761623165702051592631857075366367601009266873989441184206121894954875682048547294,895967350459632627597507647453602944654906681233027944764365031021001348882484936168329720486952943327711,29856964820279729855037263085738464,60127351070435823495403788944136432915256445744755698977312970898913062151066729622832847804144489664310025492961,334955235183432349224063532192065497165987054537000366340993175388126190450459275275892395611743617154293309812873698,33103031852387927499872723498965475,296348689945574140288227841186072373810432578909477348,4035078225666223844109835560475036096032258791893344881330640740729715024320625405391190180810793897662114551786987690469,1287211731688925273599216377685689891085294655686056422,287039593912250094205926764865189809439232797196992704705204204249580410170549775591417073575771013065018127722721924534820248039,66690577303360200516638482261790904947753847081882024176359913,68544123977586406339225081124396380425336101555764671354508587194494162658481561832671391386698351934933061507562,69453588510943374591651132151249517166064982632295478982515769526412897763389643388821042551633058284,150107657984025849329317735481166868749324091806182065325002124071647879046574595108557083563187935725,1508504272357902779359747214662607307819340354337673047309900707215383299050243125981723883435262712666913316174258581618355064642030,19262901070472419506052727257298001255843390051432564629053709035213313803199641695427859974625237893144424671844502063008751885941316079,1075146929833946595020740262955442501394627021605314452815962315366987359835375199864191665930706960357872,2308641084900911383697794528023898035067377,26043505326505768456881824881744371,5527941436435217872504663831789277335879119953372739724685865681229776930799111721036453900675873581460996073083732335092,9247955383469784257010539413024533209279294863701780015318555609285387668879657240837136324975302779280136693,305933789917263753835054436812344834867028202520739027591671849548916139100020071208156136905090005668224697719846056171635305202676478201408332255762349731631847283199]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 540048861758505323041942526085248725891472309427930123372666600043757572510956956172573335706011100368990454751597083468156695040258365942846424102824657879791731119152064772366704420127817236060958494171287428385588163091780504149996859890278936057390000038768399808261473725719349800882373185125690515926472012660716182252482015697630904715807189427972470506302548312617534039385206817220463587657833585441658679384875323592762852473305740035546907904007895546933959681944399420153398020090317581257670944775014475057505975744591324790726038633070567485113464059653593710363196670171831900001658871130869773973915399942449888007633535837681567898170210002011640811366218094613453719860990895155115181107269468647052130211958430016062506932177599462836577205435129288848605128298720808968401553469615757378818094033032127602012455772756950364414146169430544440593530696892322743382033250089013978104127014232952645510554437566396867474430496104641173147108569261298874642744227084006944259264586183102933069875938362893043380217100988947509785970361156313139233211589934508698994450643444741379417247307390984048731229175210201113582083089635986321380074684230617406642525404945303378912766600810094378914319799841292800657064490625276050007860794073204290692684894691087696395399757096766215059650876467032651417872803878256128362449644971993485309085688542395234053175419197891905014135218673707612357629709530177667879868857636046850982975606471346766691486654826407056559027183965127749495220363602933156189878461913877312790652729718565814120160484706005172361919559503476791308964598801482955844759785166447192461086466498690485262406117644499488537933498703117743124466684311559199489291009123343749030643038086616600146622697400583468896189348315316418034333719908280808419484718865895032782656115247352547292312112832106422844016195163435966260820812328795553780273625686078913293735509925986667731903992841024858051447195701019298235306915069647406254508468007380048626182748192308006263086663528142619175565470608906743887805134173290802195841963327114958387608422081247883065119832765578494128224762179450730896354100716400500125199571521581675725270303638778174358642032799555599030764298408429023892063659211086228311060395209855575337162370809019867999392073996990365688787271468921340494326880053143516897848658395301084854327123676206310381447245881911311566284639289666560293503320982770008518454968402947694535687051583476680877420131152173897179369217409605332474619875183071363173343498642304962812872250993371301732388430796532411898421410930968313180315548990239886162532803693042905697032970192316453825065320186074628224960203218853395039932718844801540626194372295280400957158454030725262258098024265201905328298233069708073240429708425389760169288911432294520154123194202940721002155367815476232565008825825912104366514766218135849293872822613384243414604107542298829596689665210195067004159984246856922038668638283800706657513152449511851692647146118972720625003899371163404425389607413482474546003245240410898272274604312511086551606419359594352949401304004327209663497343246335525846520000140904429924698463747369683465293633217213843455813733547289018022533741590121491016858266423597415603809731604564985442963808313096421797166293092068207069457114408023012377458194037424530735786514933817302183564380771476676040242406875088917)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [377072607212223977446200297325700205664730262337892717329083445043703844144156475888785296635724911028061353226524544788882102963,29856964820279730287382827313306348,2253230855782856356225566461389567646128465730992729655830072546286107443793281645328291076870,60127351070435823495403792425520534244967426583493275121729087279741106210360508862358852520887965414605730192274,1307903432148279707619339903489861407881539225091118855278392081956363608328865159717991848853,30659551870077698908344674964607434790391088552025040672086449156979325629306966023066,281815159004974888111431009471082797980,1287211732179710479923571814734013226645302157484759965,4277343923841411411159989283085694274148508759927642886558802539170067166004423561042713665013999195196490108248487205793,43567457720965612307584063237168035,1719484501988178956434837645094795203886634311478278708329180466435146606783503268,239270775837887565902982125778086665125,4287251065323056766639644388608619332499321916658290597426869190462997126306853811332090622621578357651126411981783931817,60127351070435823495399714374860527533297266738429970056666702729501482235016956509905947838733790380566304103338,8478221253777267257975446854973765028229873047703252173945228215143271125370652050106901304810411,33055360824657705730947772637804906316202188156402969593325870756496150138627993405502813709271204330179493815531236931771308,4287430837427688348562033910807989837688569101492921940564535216158645131074269721147474948748954544768797704932579974062,492563259969010266074314460158857441589826487812098690682830509121161704937266812780183729073454524740300622222433225,60127351070435823495403801377217343164445849119307370498936931795074879328700471550925258442266140699798538394580,1034939117892732805101744382284828561379462001359113174957371153229698531421192047776072047606,492563259969010266074347965327591080590100776107920412709850594943193368402527094366696543090528684769562060568763384,492563259969010266074314464233924283631930528599578387624464319492683895939562543760772498207348100301092667124718585,4660951425692861290489665630466275203556959900573177818772214336566359920730793277180049838194901540338244602,8578357880239132882154444372485271504126146999815740059896798194631373793896958114171621094824955,72151925796941501508868754015481038075735151620813666923821051654625350704453612679557912856343457659694958615548,8478221253777267495152021389489661501219622981670541680086096337072758320628998068565340017761277,8478221253777267495110408165546475118890290924340667186949580695420746657487335034024324252146686,8478221262729207196978529152500753528219240032275282703863119427635573170895735727084650933361663]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 24050922104479437821063697023992754743921731153699816840785562552494267474530925239703382840982862302935665609971340327319508684891919334867631905873366046028744060501082959844816871875769189977354691689170679414276585118824462268702853399476970274557749031935358636974728011649301438048963520857145205617182870163714832904198940813403873892097466108238857182629429479949427321467912281490981444644279996749354427297328321865796835986499245713399586170114079250783257539985296569449249949073304104471196871363029763612989156906166274183187641009139206017443589956039766127125815497164217977063822174243406525060209495442220587317916010721982158982588102109280106959765677588039003902029822151225484614989069479084753894573000268399827370977132006098032584765220196746215486932078684968100642060396323459107121877372563715134480860837503069153960796919899360974399915555760386489625826316352559160815077023877848473677942070548027751248905103354689037726002207081830303371443626827862310787092989757535587042139208755340845903390775915016196696975327387904820758656405008960124502131837988075268548409635585346929378217785054259123126043747429304883651597163067702915341401690753237485412575573060008172614377506224962797622257945507315776037859651713723384081721711553738464062405620405745168749000872876947856422710780530694180349818816925614811080937912841713130396329982378490858005085129616306506259888692204327663552813222361226455143504681039393723902284026065539512046781121177929247535350110163370771438050254418924467784862961081727769235327668780689035098076887189678726924459727306610189441979240868735066786756608569638823236692904950696142421848200790647560433591320956765532512523485619363652735177891593196544688859857604054825681688494266484432326930612664138888306787646005601448245740436111182845002839112752946784016280355392383813660245059032660925104322304542557622411764426774780808339781395211702126113257146705127575284142628607663293298300016107768488666935485659565504052408044902236401545943905317447474093110769825721339914486754896466886752660484375351534095346743137665280913485225151634361262454814560448866597170132681687332324124384126179073750901759554303607033284376401107927764652541594037476048876610352825696271193736069970412402191385712199429842667418061494209784929169923675073790914568801991040371390001187535544351001898471872861061345056825659143560051541371258966528234655880259174000624315487371013153880170127072861726854962900206239094986955558060117637936510437498782042390057420999023181676613218103606057966038762294934724570290873876626855117248436148257234260529972346695965322035781759555236224275340329506095723278347090598495225932947441391972798634177309713513009334567595948091223523683814012217556819373465365845786654362030223893846621488333060542849414832432446894452174930470215633196067332012630542830394010148297059813894904229755424476340)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [75759250501384472633430338871557691871229196222969101087023296841966412764745476793369116713992879206330485808128,620620080775840645785035250080101234764578615872637481268284778291411925092199193541353406800649051173056198461201409,9853439018090428861986835792979297025396838907763500456202346247324258459423657935751171516019941585744665603,620620080775840645785035250080101052765354476677828602787906485220928012233756086734755824068885164338514130985131013,9247955383469784257010539413009712726482615557220339675885763937454449214514210448956992312484664960507550726,75759250501384473100697874334213202846427284631471140696528463438802750408585649527729355096870529077470958820359,568963797081648106749226761531527734809199206612936745455592570381635732024255812001540824395274556382217,69453588510943372405911469913516569188929967842376541218822426518285365971114703540351917769441254411,8478221253777267139393489979677315574820552715133855129250784487095332067042193722454969854041101,69453588510943372405911469913516569188929967842376541218822426518285041442655106209688985019420351502,568963797081648106749226761531527734795714296564748625664593318037789065088329483793716037713375193570322,69453588510943372405911469913516569188929967842376541218822426518284960213975442650397096984606514195,620620080775840645785402372851899230558948838669277712605766787903345246907388242970807664662763650180957828771060756,44045416305794837118084422033806100496340868521222074677095657614836744334254236148122369380513229365476805276084675650100245,38182514079275919691691340844779726466633658511019382713912102595506376374213220050510950262473209455573429492758,1128900803646213896074119085199366573624811014383437779100973668022810937509286037160434592207294255176727,620620080775840645784935125687792442230450856197452303732088248151340041860805980297469274876652609835008542625602585,45397291991278341489942446702470319433278130244595036819264186001080919129364563690790161321660179007866295917659,69453588510943372405911469913516569188929967842376541218822426518284797954698612699127898267763973297,5084117238639342385668598464805278612061642447921980310278501338420301470813467181481004436912487853087791429499037523122,8478221253777267383950002497695964270166702323386854079144687605131655901332892536875907769539856,38182514079275920859837778570485915339341682263483537355954329702125287237054857494192823761735221462534824500497,4660951425692861433084174116795477307429198555887113274212034586214500966686897628928543767633916025645407506,38182514079275919691691340844779822809270738044069663432681452037555392732985078871132445221834207441371283954964,568963797081648124155782973241635413504526028796238374895265950363715688719098021265722459811049803717909,4660951425692861429011097053499637003142935932529216937052551034455805494340263272525155407078583447477918998,4660951425692861429024027579092748136975236943934318075457279939937647184174357141033476509306169176587607319,568963797081648106749226761531529170412879259050930491576812446660686530247105768840887813895680350592280,4660951425692861290489665630466286964022306890145222586997247563133574263821687273343630757639754514572614937,4660951425692861433101083349733722348228799539643166968717496376458223940013288513511763244876078064513162522,69453588510943374530735226225233406248482339168130804369390635484600410420558015978723178310097018139,38182514079275919691691340844779822809270738044069663432681452037555392732985078871132445221834207436971895266588,2351428351841746557820441129650270662258827393619591501279410368453626623447206715303428215405360549327163251924963650328779584281885,38182514079275920859837778570485915339341682330883404425663528947987379740021769711728526202563745851926110117150,4660951425692861433089147713506344149953331440286431622438408516555167426532709688158162237886616988194807071,2562385145275783352007236166354324781954008188908629093430992775860576812426114243353187285440087799933214280069016558880,4660951425692861433098099410315263628375867254381808830282923850328285766495398254564083616061902181003009313,4660951425692861429011097053499632479793486376981366560053858276931192082980357235253480083711582948768718118,113403480376483468098813305151849226512773905597491690346023299317119253089862985762118952,2297891170954205177217217207593,568963797081648120676098766498978799314420469001793242823331939235425765385511671637510542748722311306538,312791155337428343683791082049420922038956750615644562781794571744098116210120684699884902623194776685097602552798507,6807756806735113379503879489908366328948323353742458045281662404042030,251173976469248748401692321237699482986966920389545466169533017061475297476867906122030386,2057521728749506507145577166018830809966590731452641359267069016023921478007046517847980514615,523346077309943452958940912441898004820379645304070900034067034446054347539138468303172953948683975826265055330147640,523346077309943452958907492829670261189767135390049228368363015828950494191585374350806179050867590297618841627368775,63885019202873956660026973316201855726529984424386778435388816358652803098970454348262080659717448259992014658889,568963797081648107744116171714152872927372747146346864947876999129655227269646518783886594928215815462218,312791155429172772461854220338497494226136708168312833772752591676666380037414105781326316247921144996389809601748299,69453588600573953168168382176946263265176668631372955353058527780815833488822163186959091963971870076,69453588600573953168168374939498785443797760228959186511219369496889604939923195576045251485388348907,568963797815901824353635401614931211044800283645293331364307664799001345710400175601840883810163214097919]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 709412657870996268906678827536966322369572314219492205546603162894304275146554585854959404569527017659188956941608066985545860863638293836822627524272856510972701540721069423991852488061611832320301704704061489129109863480988796035047004924417817874158108895035541271096015929260952829411811356713116675826562911243896602150583566818506834888036423590643831835338814922251831949624138499544791236176207405794185965916079732099872294754757991300317561388808679977418979594160397214112169491012434346528913298154292957509904649014233992952323341698401414191252021800614108632305590365431816935992785724617077422584182191207805482042135397908063241106092366682356797939646040106967960421150271109421385563723485278801389503124760751628969575469596825114883906631521120592974798360513519040488644936147775093531440504526253277001793040689377978197275040691651296570894260054067148098288889740998610823563988724367784388673475301243751727567156483617648637452394880312278976904509210590023910020225567375815475456347874508184685023539508880463980388907349332698530593170281905665458636084488258899449094677332426393321229634871208219103353299746960723423814604971950491649006063727169219412411655154588385934761981121379538657274058711843522750534475104465903279980782377913098613555887358060860109471287106992235688368241057080444158865036099831789871015403696646178041816669643746047113511860223416904650976977075400621054068831728609405955029724191853163134641810359320612445938147363992970729752736208160182933843164059183554525082393073658275409063931323673942376429882976011383173718980529238810235029382014959516618061388210759480602622997740548690557718790182567087989282887057244333021004370020289832105879358790081627284222540288570669812992530117679797393892122694642282051404745959026067460205308790507605556264491032778076690614559731405147687104680783396496849360502504765816150132437357051701448456286726554405789308941716792181353659160616194719480696511053953176420402448249089804217533143850761839878988705841356288959836335403993290255804703515744305068060856573661119734091549901335385468259000101380911142472184289710968597801567113192239485250839892357226504907901030009270357562315480357214653469437693216325029919254212598710397200950310292635588885173707195691745898300321195884361640711007815633315179775176118324499627960701704656886626794111881186229161678393753811794699098489032972318519364660573805853903404185200956515926455566385292546021101418885572154834024337026672490300655513776218663398079818335443984019391556575500782786221065315157296370050581968753725797988705953409333103097262913576551275058571932125817824532020450606422680621809537656521312358844137283547603996853867966014868801723398249498791716976186026819923698976845797216167293494783608488422181099823009157514116645929814382394989107117103874577000630682576046738753832163355983639456285199830255426127476150471773085318590620031520836541527986025410462689302449933597858471107653235618198412407679997260848627508799641691044967406307323001425690217675572613045512154331211885593738331476522278408556200534997622534727014)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [8478221253777267139393489979677338613893199418816843483580282746969073573232672087483090204728856,8478221253777267191271966006801815085344583268930175411303433121018910168829597021248152395685522,4660951425692861290489665630466286964022306890145222586997247563178148526975717635636284817118433524752424601,1034939117892732805101744382284829766681083890048805731356252857234009957116719778902118080155,8478221253777267406182083631260673794304571111202612355070885634492983762767435682523417545907897,8478221253777267406182083631260673791492331445054932386972524660934644196908748666395228660407996,68544527687098608882681550775653328805572664690255747247762003188999489723561239545072985953415069053870177099453,8478221264718500142614057218333616389699536799395585809932095610376627810842140665634537150193342,36835133924361464053129043805445823,68544527687098608882681550776260242384817798888641036650262653532148522027272286596084405767742786048005727428290,68544527687098608882681550775531741550233150487047883939761155148199774431810291626119958849956330520917122850500,8367251914929596776180628747227190165914628685228427032499399709592037697212789644248567269216630450868559561,75759287204082110081225875592272729310141614177325243614509075824946345756643948514753443216162825806302079459019,1034939117892732805101744382284828561379462001359113174957371477797769791419334041928057593550,8385599903856949976717097365550965210577041642386510995739951737335710092895743873134744531876456601820962513,75759287204082110081168838584935600842829481418784541276123580823139357318658403569246990255459762959680268246740,9247959863779554453275140339871264437654718285711379139274349164078502186359124825421806627067913349179219670,46029370997585934746850622232141138369896960548616889255022312988087946437551714924858036592038457860253764263598171663474392,8478221253777267406182083631260673791492331445054932386972524660447797017599654098662596032962265,137805273882594469735610221799103381638459410803732245387159396567254228365962889206301462464034873053,523346077309943452958106456948490250341036442036425235140702822073139127837565252656890432825117135787218433243979486,568963797815901824352481890085316206091286304382749949477621925587014627256086221913162740272498483502821,13782475052113687386152574976848381959393064646449728554656575138465139186942384447210,69453588600573953168027571758986208950165510150854769695237891556509744353617073840907757308631686912,16876708003264511321536723452796709,8478221253777267206093353429178288102373909016189907584620352132266089102584730516849529528098604,9247955383469784257010539413031942093739088767143335065062470874639436740554747836301848493827059095934443309,5416985386986079274604538536111143312531136579919948155119380159131725251837117211380974874893800503342182241988237172527,4660951431708034627252738910264212866061103622567108697688836628433654574599115546386701222304766683294834594,1021393056021679293967361818671375244855968116065056984876801838971869908459108920188114676157577045319589,11062432868255598317423540472862642655735324583,14185323849530186248717684835089454751280113242865228627042918146568234129006868026145279081291691,12316335193099389926622040842191096651002746785803157453339256739723791868948807544875187255222188,15253317367490641289915195688174230808581465504043555012016438950479343991897188301156760124759981,16855307644431323851711461967801394894533493895811044589476720156346008786232668713673981689962414,8478221253777267206093353429178288101168705482995664877963880563010217150693078271512434901622703,8478221253777267206093353429286131181658564262039650230448757862002810248268827067716463501615024,69453588510943372952324165605588531192077068087856388798214548542667949812513949630378462571646787505,8478221264221176906172608676777405494366583268081816559331119381504152742219441985494840028274610,111563271380357397891528260627464857359771680111970967888239929910832078626236691056199647524938686402,456861599384835148485780654399059541910067734804839219519751763530983530569669,1408686132440555087786576685064967190600731636546305918903402871778051134836711825389611125267942702046239465541439829951388869304267,5541661620029094420158990075985146415195084258373417580476585205210073135908679066709408204858615169089118161,63734712477582446506636198213992827467469599112905890390985083405979988855337527638496339237714965029406931787736,1034939118256998090822469112704062971249892773985077158683168459646801354203953343061360222182,4277164151736871524390078116308767484780859133411222857935077813591047737628968989018852313272686745549784312542505574387,774433391252513131819386903836154653095024814144371384831720478658759835599050719098322667405188131902401718191244046688226063047980964703739903]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 18030105448818553609889515574212963594290442587444111080135614180852741395824077558755652821063003073068957357606458642502968737225351168511915609853548068636729380722371616473245939872369564842316597755271353933914574209680692577413047987551528407517193744711770228290859606263225045117297308811629188068310616826221622877707872651391607090128986967331298892606052430907042474784653406013989422898002486481406230959915070500428595301398353984166619251378468437355905269721646094838154352160467578734500046640465035988905410287257494952855727617257077400643258425110426830955624992872477389832869905301261607917607604163608033444510735865066664483557959263068819155339031756030133095540350260829196049894504246103583981624959582600676436395434027029037045173098977546261948166188552437719011125372346056620045513944607518404606814015478388826222915817259531102350274234800571929725145729707609875973138932576301780940161042452584862088239430539016556687663264758135407493281252709817016126372176022418788764442593740512988738675872610184795033441244861294505661009014118869052755298375425395684250631717384508338968570791471901125901436705920176476998507975944005997812106208344854040470387019673002103607196217188743916396955259765421435698431804268561839625465626735337097403562397924457300981205234541258700454560816009185710017696827347473754046809070548947082460645198655922948983011018967498496875869232712336764334129491846655822666988142619326640750302119506442965767770908550774222850131601989041411539757623160246705757101822004511869345597657007345439095255824934429057032539877427650865958835203267824511711640245753014436583697999785355503279146440228095964537730868479930545935702340749217277983616094505255982732159985521050812904071643071560354418798411262708488007224049937115810762768902929852495012495426008512172375793285604928417562049841658161726891471081803598708286212859741546456021194633670483625342844149672926774499121233631301775753701255765808883716770224136731218803945156769074268974491361087069778149469723703560214144913566411492470576220724148941410948076514816182292883045241698177411105225409565835258974377164525452140664439810896325395603170913951838537735256141238400939686289374516686043084994201978307246130898075902044758214167039517651323041551896482713226028910228006915846076163656152390094813307908206754373305149347814634047109886620519046815744290256517634039007450652971155312593625726234496279708703194419562150991639422953280586798732272828721881530487636524584080273676136277000908725749345883935041122483750325655099533509923604704780317834193067278135815294562902191146899640384630200532394225451087056500601650275661565137661154883903805436683061772554310151145559001098232301546426631777047360429781670081802707070349355844818465227544270455164245206660320552940784387156601629469937574274814673611023844654301360532723096750902967990666631270862512429094728638001084468349944355535444237015393613119856192863883521542629204203892179452794275423776255129239683802590957631365010861111957124077694896658889017221942322011896260409932820536381812079120682501514680358851214920309431410493701805429202067088854340530972910977833844721060958728142038852918501916253111701102749069855842789410826019299802574780333)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [126335341539640234997771531040628486496516357587782369989913470850813880802994348250734789]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 198 s8 8192 (Replay.Compact.unpack 198 8192 65769962250679916138255283758697888853354126949563424407767372312510973307700866712595889471538976287051278749216297927306610274906201103083951244738682132611976175444752243863092948633264103737666975051733237162809444335471572745482386314046735760640350323318269935281404672531707001542683847847166149105522513688929801437887548254202818820346017101579161466000551025011366678454136156606479455859623316533451897878600097629130131341359865584333500871901940447850849300281989356335401884498367897356171293614689357178760347731878429230184014215052221853106289878505493019455173379631699540038603852714080186285772215413380167026448861511592105561854929656110437861526263526636155866506850205589358350032187158027514262418629402843476773315901754932704349944008975004175569647549056241025457851307094784140446786685675010122218933043763464449918247897514530382459367147639779279369692298123681951695842008218131360791015910631607056632509390126449620461192557700900034162242962807102015375629991933896366879004578235854962404124244160761521693411670490614904)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634385750201330966192741369567648110473598464312672965099528 := by
  have h := step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))) 8389
  rw [show get s9 8389 = 32566525367594646634385750201330966192741369567648110473598464312672965099528 by decide +kernel] at h
  exact h
end Q7.FiveReach.Reuse27
open Wedge Q7.FiveReach CertFive
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertFive.Valid f (CertFive.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertFive.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem coord27 (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634385750201330966192741369567648110473598464312672965099528)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b36 : f 36 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634385750201330966192741369567648110473598464312672965099528 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634385750201330966192741369567648110473598464312672965099528 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=72 ∨ z.val=99 ∨ z.val=113 ∨ z.val=120 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b49,b56,b60,b61,b62,b63,b65,b76,b77,b84,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
  let p : Wedge.Path := fun i => (s i,q i)
  have g : Good p := ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq),adj⟩
  obtain ⟨t,u,h⟩ := projection p g
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [sh]
    simp only [List.append_assoc,jumpsRun,stepRun,lastRun]
    decide
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [←eq,cnt] at h
  have ne : s 0 ≠ s 51 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last,List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [i,j]
  have incl : ([0, 12, 48, 21, 60] : List Nat) ⊆ u := by
    intro x hx
    have m : x ∈ ([0,12,48,60,21] : List Nat) := (show ([0, 12, 48, 21, 60]:List Nat) ⊆ [0,12,48,60,21] by decide) hx
    have lt : x < 64 := by simp at hx;omega
    exact Carries.port (has x m) lt h
  have full : ∀ x,x ∈ u ↔ x ∈ ([0, 12, 48, 21, 60]:List Nat) := by
    intro x;refine ⟨?_,fun e => incl e⟩
    intro a;by_contra no
    have b := (List.nodup_cons.mpr ⟨no,show ([0, 12, 48, 21, 60]:List Nat).Nodup by decide⟩).length_le_of_subset
      (show x::[0, 12, 48, 21, 60] ⊆ u from fun y hy => by rcases List.mem_cons.mp hy with rfl|m;exact a;exact incl m)
    simp [h.size] at b
  have hp : Physical u t p := ⟨g,h,ne,fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 21, 60] by decide) hx))⟩
  have result := Reuse27.last (total t p u) (Reuse27.link (t:=t) (p:=p) (d:=u) hp
    (fun x hx => incl ((show ([0, 12, 48, 21]:List Nat) ⊆ [0, 12, 48, 21, 60] by decide) hx))
    ⟨60,by decide,incl (by decide),fun x hx => (full x).mp hx⟩)
  have b1 : total t p u 1 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 0) (portPin (p:=p) (d:=u) (t:=t) hp 0 0 (incl (by decide)) (by decide))
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b32 : total t p u 32 = true := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b63 : total t p u 63 = true := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j2.mpr trivial)
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b76 : total t p u 76 = true := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j1.mpr trivial)
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b36 b49 b56 b60 b61 b62 b63 b65 b76 b77 b84 b86 b112 b113 b125 b127

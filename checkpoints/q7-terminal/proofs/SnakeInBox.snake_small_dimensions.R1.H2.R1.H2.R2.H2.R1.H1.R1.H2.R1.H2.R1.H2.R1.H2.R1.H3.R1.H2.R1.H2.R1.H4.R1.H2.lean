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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589)) (.fork (leaf 4342021) (.fork (leaf 4374789) (leaf 8246941245443)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)))) (.fork (.fork (.fork (leaf 4210951) (leaf 13745036271623)) (.fork (leaf 13745036271621) (leaf 653673446877058986332691415044))) (.fork (.fork (leaf 18143619719177) (leaf 4227337)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 41233498071043)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 42334217707533)) (.fork (leaf 42334217674757) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463))) (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4342031) (leaf 4374799)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18143082831881) (leaf 44531361898505)) (.fork (leaf 44532435656719) (leaf 79716807745551))) (.fork (.fork (leaf 44532435656713) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4342033))) (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 46732801122309) (.fork (leaf 64327134912533) (leaf 47830433718279)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832446984199)) (.fork (leaf 48930482233367) (leaf 84114854322199))) (.fork (.fork (leaf 84114854322185) (leaf 85214231765019)) (.fork (leaf 85218258296859) (leaf 85218258313243)))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 51129505521691) (leaf 18144022454287)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 17044242358287)) (.fork (leaf 34636696870927) (leaf 35736342749209))) (.fork (.fork (leaf 35736342749201) (leaf 53330676293663)) (.fork (leaf 35736342732825) (leaf 35736342732817)))) (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 713101823203087120943374598160) (leaf 4342049))) (.fork (.fork (leaf 54428443107331) (leaf 29140078338053)) (.fork (leaf 727958917284696616160911966214) (.fork (leaf 727958917284660587363893002246) (leaf 34638307647527)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4358439)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95110776053773)))) (.fork (.fork (.fork (leaf 95115071037483) (leaf 95111849844781)) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4374829)) (.fork (leaf 61027123585039) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4292911)) (.fork (leaf 4358447) (leaf 4374831))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 63225610018867)) (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533)))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 65425170161715) (leaf 100613300346919))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 35738356228151) (leaf 66528439902263)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4276535)) (.fork (leaf 4358455) (leaf 35737953558581))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (leaf 66524279136281)))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524279119897) (leaf 66524816023577))) (.fork (.fork (leaf 70926620696633) (leaf 35738222026797)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 35738356244535)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 69823216672815)))) (.fork (.fork (.fork (leaf 70927023349823) (leaf 35738356260897)) (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (leaf 802244386511814693861076803650))) (.fork (.fork (leaf 51132995575877) (leaf 4243781)) (.fork (leaf 4342085) (.fork (leaf 4391237) (leaf 807196751205662003570263212038)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 807196751205625974773244248070) (leaf 4211015)) (.fork (leaf 50033081294923) (leaf 58829174317131))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (.fork (leaf 4309323) (leaf 4342091)) (.fork (leaf 4391243) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 4243789) (leaf 4342093)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391245) (leaf 52232104534031)) (.fork (leaf 61028197556239) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 62129856716879) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4342095) (leaf 62127843434573)) (.fork (leaf 44535523155985) (leaf 62127843434513))) (.fork (.fork (leaf 62127843418129) (leaf 50033618231379)) (.fork (leaf 63227757764691) (.fork (leaf 48934106603603) (leaf 841863304062557166928214392852)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528305946709) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758)) (.fork (leaf 4211031) (leaf 4342103)))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526426882073)) (.fork (leaf 66526426865689) (leaf 52233044189211))) (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909905947) (.fork (leaf 52232909840411) (leaf 67626341195803)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 50033349713947) (leaf 67626072629275)) (.fork (leaf 53332555817037) (leaf 51132995575837))) (.fork (.fork (leaf 861672762837928402911926845468) (leaf 4325725)) (.fork (leaf 4391261) (.fork (leaf 69825364451415) (leaf 69825364418639))))) (.fork (.fork (.fork (leaf 4366867) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 57731139264581) (leaf 64328209031237)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876711)) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (.fork (leaf 70926621089897) (leaf 61030076801099)) (.fork (leaf 67627146567755) (leaf 62129722712109)))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 62129722466349)) (.fork (leaf 69826572574827) (leaf 62129856929871))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826438324271) (leaf 69826438094895)) (.fork (leaf 70927023743087) (leaf 62129856946281))) (.fork (.fork (leaf 62129856946257) (leaf 62129856913489)) (.fork (leaf 62129722695761) (leaf 911196409186092209084383756336)))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (leaf 65428794531939))) (.fork (.fork (leaf 67627683438643) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 66528306045013)))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 69827109511283) (leaf 66528440377431))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440148023)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 66528440295513) (leaf 66528440295481))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (leaf 4276601))) (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827243696219)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 28] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (leaf 137997233119339))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 4268551) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 4325759) (leaf 4358527))) (.fork (.fork (leaf 4391295) (leaf 70927023808625)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743041) (leaf 70926621089857)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4571523) (leaf 108311090339971)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 4505989) (.fork (leaf 4538757) (leaf 78624276406403)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4407687)) (.fork (leaf 4473223) (leaf 4505991))) (.fork (.fork (leaf 4571527) (leaf 84122371432583)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 88520954880137))) (.fork (.fork (leaf 101716168220809) (leaf 128106594902153)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 113810124972175)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))) (.fork (.fork (leaf 131405532487823) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 79724190703633) (leaf 114908697059345)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 99516339658901)) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)))) (.fork (.fork (.fork (leaf 134704470073493) (leaf 4473237)) (.fork (leaf 4522389) (leaf 100615985504407))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 101717107744919) (leaf 119311441272983)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101715631349909) (leaf 119307280490633)) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352))))) (.fork (.fork (.fork (leaf 123709622067353) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4473241))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 87421711769627) (.fork (leaf 120407060602907) (leaf 120407194820635)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 4571547) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (leaf 87421577519247)))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (.fork (leaf 88521223381137) (leaf 123705863938201)) (.fork (leaf 123705863938193) (.fork (leaf 123705863905425) (leaf 124805644050563)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 100617059360903) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 101717107876007) (leaf 105015642808487)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 101716168335525)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 4571561))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))))) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493))) (.fork (.fork (leaf 4489645) (leaf 4555181)) (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 131403384971431)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (leaf 4489647)))) (.fork (.fork (.fork (leaf 4571567) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833321) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 100617327796375) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714710)) (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 101717107875993)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101716973658265) (leaf 103916399665325)) (.fork (leaf 139100905971885) (leaf 105015911309487))) (.fork (.fork (leaf 105015642808479) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 1119166712108040132263515553860)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 1119166712108040133912984830020)) (.fork (leaf 114912724066501) (leaf 119311307448517))) (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4587973) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 119311441666247) (.fork (leaf 4587975) (leaf 128106595147973)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311039013061) (leaf 128107132035269)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))) (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4407755)) (.fork (leaf 4489675) (leaf 4587979))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4506061) (leaf 4587981))) (.fork (.fork (leaf 122609439695047) (leaf 131406606491851)) (.fork (leaf 122609439694991) (.fork (leaf 131405532717199) (leaf 122609439662223)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)) (.fork (leaf 4407759) (leaf 4489679)))) (.fork (.fork (.fork (leaf 4587983) (leaf 123709085573325)) (.fork (leaf 114912858316945) (leaf 123709085573321))) (.fork (.fork (leaf 114912858284177) (leaf 123709085573265)) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 1153833264669805403740172337234) (leaf 4407763))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4522453) (leaf 4587989))) (.fork (.fork (leaf 122609976533143) (leaf 119311441764553)) (.fork (leaf 123709622509769) (.fork (leaf 123709622509721) (leaf 119311441666201)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 119311307448473) (leaf 123709622395033))) (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 138003407790235) (leaf 123709890977997)))) (.fork (.fork (.fork (leaf 139103322218715) (leaf 139103053766861)) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717709) (leaf 121510330736797)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224555229) (leaf 123710025195727)) (.fork (leaf 123710025162959) (leaf 123710025097375))) (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)) (.fork (leaf 4489695) (leaf 123710025212121)))) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 127008962797667) (leaf 127008828317795))) (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (leaf 134705812644067))) (.fork (.fork (leaf 128108474425541) (leaf 128108608643239)) (.fork (leaf 127008828350631) (.fork (leaf 1203352075904991068102371623014) (leaf 4555239)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 128108474212521)) (.fork (leaf 132506789159081) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 129207851638955) (leaf 130307900154029)) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (.fork (leaf 131407411798191) (leaf 131407143362735)) (.fork (leaf 4530727) (.fork (leaf 138005152948451) (leaf 138005018599635)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664576181) (leaf 139104664330421)) (.fork (leaf 1238016210762704572061983604852) (leaf 4473333))) (.fork (.fork (leaf 1242968575382764907674482425974) (leaf 4407799)) (.fork (leaf 4497955) (leaf 139105067229403)))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (leaf 139105067163835))) (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 139105067180253) (leaf 4465183)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751841)) (.fork (leaf 141304224686305) (leaf 141304224555201))) (.fork (.fork (leaf 1267728283084220674327277207680) (leaf 4489729)) (.fork (leaf 4522497) (.fork (leaf 4588033) (leaf 1089541))))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1548349))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (leaf 1712209))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1794139) (.fork (leaf 1810525) (leaf 1826911)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 44 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 1892455)) (.fork (leaf 1908841) (leaf 1925227))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 2007157) (leaf 2023543))))) (.fork (.fork (.fork (leaf 2039929) (leaf 2105473)) (.fork (leaf 84122370514961) (leaf 137998441078801))) (.fork (.fork (leaf 96217535471641) (leaf 99516070404121)) (.fork (leaf 117110135758901) (.fork (leaf 138000991215671) (leaf 9663807499)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 11 22 (by decide)),(uniqueC h sub rfl (by decide) 11 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 41 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12080734260))) (.fork (.fork (leaf 12214951990) (leaf 13422362635)) (.fork (leaf 13422911560) (leaf 16912572540)))) (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664225296) (.fork (leaf 109960827043856) (leaf 112159850332176)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩,⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (leaf 138548129792016))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 13422977096)))) (.fork (.fork (.fork (leaf 14228283476) (leaf 16912638076)) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 13422362659)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩,⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 26 0 (by decide)),⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13825761358)) (.fork (leaf 14228414548) (leaf 14362632278))) (.fork (.fork (leaf 16912769148) (leaf 98967723868206)) (.fork (leaf 100067235512366) (leaf 11677491246)))) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 12080144436)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 1 42 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 22 0 61 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 138550545711156) (.fork (leaf 12214362166) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (leaf 116560447045686))) (.fork (.fork (leaf 117659958689846) (leaf 138550679928886)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16913031292) (leaf 112163608428616)) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (.fork (leaf 117661166649416) (leaf 138551887888456)) (.fork (leaf 113263388508236) (leaf 116561923440716)))) (.fork (.fork (.fork (leaf 117661435084876) (leaf 138552156323916)) (.fork (leaf 116562057658446) (leaf 138552290541646))) (.fork (.fork (leaf 138552693194836) (leaf 138552827412566)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2629643)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩,⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩,⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629771) (leaf 3022859)) (.fork (leaf 3022987) (leaf 3088395))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3481611) (leaf 3481739))))) (.fork (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3743883) (leaf 3776523))) (.fork (.fork (leaf 3776651) (leaf 3940363)) (.fork (leaf 3940491) (.fork (leaf 20335165456) (leaf 20737818640)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩,⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 11 1 (by decide)),⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 0 47 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543125008) (leaf 22885302288)) (.fork (leaf 24764350480) (leaf 25301221392))) (.fork (.fork (leaf 25703874576) (leaf 27448705040)) (.fork (leaf 28522446864) (leaf 28925100048)))) (.fork (.fork (.fork (leaf 29327753232) (leaf 30669930512)) (.fork (leaf 30938365968) (leaf 32280543248))) (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 3088531) (.fork (leaf 3285139) (leaf 3350675)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 41 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 62 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩,⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩,⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 59 0 (by decide)),⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481747) (leaf 3580051)) (.fork (leaf 3596435) (leaf 3842195))) (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 3022883))))) (.fork (.fork (.fork (leaf 3023011) (leaf 3088419)) (.fork (leaf 3137699) (leaf 3285027))) (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3530915)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩,⟨(endpointC h 16 1 62 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩,⟨(endpointC h 16 0 19 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580067) (leaf 3743907)) (.fork (leaf 3776547) (leaf 3776675))) (.fork (.fork (leaf 3842211) (leaf 3940515)) (.fork (leaf 18322145326) (leaf 21543370798)))) (.fork (.fork (.fork (leaf 22348677166) (leaf 22482894894)) (.fork (leaf 23019765806) (leaf 24764596270))) (.fork (.fork (leaf 25301467182) (leaf 26912079918)) (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 29327999022)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 41 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 38 0 (by decide))⟩,⟨(endpointC h 22 0 42 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 11 1 (by decide)),⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30670176302) (leaf 30938611758)) (.fork (leaf 31072829486) (leaf 31475482670))) (.fork (.fork (leaf 32280789038) (leaf 18322194484)) (.fork (leaf 20335460404) (leaf 21543419956)))) (.fork (.fork (.fork (leaf 22348726324) (leaf 22482944052)) (.fork (leaf 23019814964) (leaf 24764645428))) (.fork (.fork (leaf 25301516340) (leaf 25704169524)) (.fork (leaf 26912129076) (.fork (leaf 27448999988) (leaf 28522741812)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 38 1 (by decide)),(endpointC h 22 0 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 37 0 (by decide)),(endpointC h 25 0 38 0 (by decide))⟩,⟨(endpointC h 25 0 42 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 62 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925394996) (leaf 30670225460)) (.fork (leaf 30938660916) (leaf 31072878644))) (.fork (.fork (leaf 32280838196) (leaf 18322210870)) (.fork (leaf 20335476790) (leaf 20738129974)))) (.fork (.fork (.fork (leaf 21543436342) (leaf 22348742710)) (.fork (leaf 24764661814) (leaf 25301532726))) (.fork (.fork (leaf 25704185910) (leaf 26912145462)) (.fork (leaf 27449016374) (.fork (leaf 28522758198) (leaf 29328064566)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩,⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 22 0 (by decide)),(endpointC h 26 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 37 0 (by decide))⟩,⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 62 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 11 1 (by decide)),⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30670241846) (leaf 30938677302)) (.fork (leaf 31072895030) (leaf 32280854582))) (.fork (.fork (leaf 2236611) (leaf 2482371)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2728003))))) (.fork (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3088451) (leaf 3285059))) (.fork (.fork (leaf 3285187) (leaf 3350723)) (.fork (leaf 3481667) (.fork (leaf 3481795) (leaf 3530947)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩,⟨(endpointC h 26 0 38 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 1 22 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩,⟨(endpointC h 32 0 19 1 (by decide)),⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580099) (leaf 3743939)) (.fork (leaf 3776579) (leaf 3776707))) (.fork (.fork (leaf 3940547) (leaf 18322358344)) (.fork (leaf 20335624264) (leaf 20872495176)))) (.fork (.fork (.fork (leaf 21543583816) (leaf 22348890184)) (.fork (leaf 24764809288) (leaf 25301680200))) (.fork (.fork (leaf 25704333384) (leaf 26912292936)) (.fork (leaf 28522905672) (.fork (leaf 28925558856) (leaf 29328212040)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩,⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 37 0 (by decide))⟩,⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 62 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩,⟨(endpointC h 35 0 19 1 (by decide)),⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938824776) (leaf 32281002056)) (.fork (leaf 20335657036) (leaf 21543616588))) (.fork (.fork (leaf 24764842060) (leaf 25301712972)) (.fork (leaf 25704366156) (.fork (leaf 26912325708) (leaf 27449196620))))) (.fork (.fork (.fork (leaf 28522938444) (leaf 28925591628)) (.fork (leaf 29328244812) (leaf 32281034828))) (.fork (.fork (leaf 18322407502) (leaf 20335673422)) (.fork (leaf 20872544334) (.fork (leaf 21543632974) (leaf 24764858446)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 37 1 (by decide)),(endpointC h 35 0 47 1 (by decide))⟩,⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 59 0 (by decide))⟩,⟨(endpointC h 37 0 62 0 (by decide)),⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩,⟨(endpointC h 37 0 25 1 (by decide)),(endpointC h 37 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩,⟨(endpointC h 38 0 26 0 (by decide)),⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301729358) (leaf 25704382542)) (.fork (leaf 26912342094) (leaf 27449213006))) (.fork (.fork (leaf 28522954830) (leaf 30938873934)) (.fork (leaf 32281051214) (leaf 18322456660)))) (.fork (.fork (.fork (leaf 21543682132) (leaf 24764907604)) (.fork (leaf 26912391252) (leaf 28523003988))) (.fork (.fork (leaf 30938923092) (leaf 32281100372)) (.fork (leaf 18322473046) (.fork (leaf 21543698518) (leaf 24764923990)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 62 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩,⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 27449278550)) (.fork (leaf 28523020374) (leaf 30938939478))) (.fork (.fork (leaf 32281116758) (leaf 20336050300)) (.fork (leaf 20738703484) (.fork (leaf 21544009852) (leaf 22483533948))))) (.fork (.fork (.fork (leaf 24765235324) (leaf 25302106236)) (.fork (leaf 25704759420) (leaf 26912718972))) (.fork (.fork (leaf 27449589884) (leaf 28523331708)) (.fork (leaf 30670815356) (.fork (leaf 30939250812) (leaf 32281428092)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 11 1 (by decide))⟩,⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 47 1 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩,⟨(endpointC h 61 0 25 0 (by decide)),⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩,⟨(endpointC h 61 0 62 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩,⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589)) (.fork (leaf 4342021) (.fork (leaf 4374789) (leaf 8246941245443)))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)))) (.fork (.fork (.fork (leaf 4210951) (leaf 13745036271623)) (.fork (leaf 13745036271621) (leaf 653673446877058986332691415044))) (.fork (.fork (leaf 18143619719177) (leaf 4227337)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 41233498071043))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 42334217707533)) (.fork (leaf 42334217674757) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 668530539777937239348428750854) (leaf 44535522664463))) (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4342031) (leaf 4374799)))))) (.fork (.fork (.fork (.fork (leaf 18143082831881) (leaf 44531361898505)) (.fork (leaf 44532435656719) (leaf 79716807745551))) (.fork (.fork (leaf 44532435656713) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4342033))) (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 46732801122309) (.fork (leaf 64327134912533) (leaf 47830433718279)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832446984199)) (.fork (leaf 48930482233367) (leaf 84114854322199))) (.fork (.fork (leaf 84114854322185) (leaf 85214231765019)) (.fork (leaf 85218258296859) (leaf 85218258313243)))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 51129505521691) (leaf 18144022454287)))))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 17044242358287)) (.fork (leaf 34636696870927) (leaf 35736342749209))) (.fork (.fork (leaf 35736342749201) (leaf 53330676293663)) (.fork (leaf 35736342732825) (leaf 35736342732817)))) (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 713101823203087120943374598160) (leaf 4342049))) (.fork (.fork (leaf 54428443107331) (leaf 29140078338053)) (.fork (leaf 727958917284696616160911966214) (.fork (leaf 727958917284660587363893002246) (leaf 34638307647527))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4358439)) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (leaf 95110776053773)))) (.fork (.fork (.fork (leaf 95115071037483) (leaf 95111849844781)) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4374829)) (.fork (leaf 61027123585039) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4292911)) (.fork (leaf 4358447) (leaf 4374831))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 63225610018867)) (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533)))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 65425170161715) (leaf 100613300346919))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 35738356228151) (leaf 66528439902263)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4276535)) (.fork (leaf 4358455) (leaf 35737953558581))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (leaf 66524279136281)))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524279119897) (leaf 66524816023577))) (.fork (.fork (leaf 70926620696633) (leaf 35738222026797)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 35738356244535))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 69823350956091)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 69823216672815)))) (.fork (.fork (.fork (leaf 70927023349823) (leaf 35738356260897)) (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (leaf 802244386511814693861076803650))) (.fork (.fork (leaf 51132995575877) (leaf 4243781)) (.fork (leaf 4342085) (.fork (leaf 4391237) (leaf 807196751205662003570263212038)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 807196751205625974773244248070) (leaf 4211015)) (.fork (leaf 50033081294923) (leaf 58829174317131))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930)) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (.fork (leaf 4309323) (leaf 4342091)) (.fork (leaf 4391243) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 4243789) (leaf 4342093)))))) (.fork (.fork (.fork (.fork (leaf 4391245) (leaf 52232104534031)) (.fork (leaf 61028197556239) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 62129856716879) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4342095) (leaf 62127843434573)) (.fork (leaf 44535523155985) (leaf 62127843434513))) (.fork (.fork (leaf 62127843418129) (leaf 50033618231379)) (.fork (leaf 63227757764691) (.fork (leaf 48934106603603) (leaf 841863304062557166928214392852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528305946709) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222))) (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758)) (.fork (leaf 4211031) (leaf 4342103)))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526426882073)) (.fork (leaf 66526426865689) (leaf 52233044189211))) (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909905947) (.fork (leaf 52232909840411) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (leaf 50033349713947) (leaf 67626072629275)) (.fork (leaf 53332555817037) (leaf 51132995575837))) (.fork (.fork (leaf 861672762837928402911926845468) (leaf 4325725)) (.fork (leaf 4391261) (.fork (leaf 69825364451415) (leaf 69825364418639))))) (.fork (.fork (.fork (leaf 4366867) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 57731139264581) (leaf 64328209031237)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876711)) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (.fork (leaf 70926621089897) (leaf 61030076801099)) (.fork (leaf 67627146567755) (leaf 62129722712109)))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 62129722466349)) (.fork (leaf 69826572574827) (leaf 62129856929871))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))))) (.fork (.fork (.fork (.fork (leaf 69826438324271) (leaf 69826438094895)) (.fork (leaf 70927023743087) (leaf 62129856946281))) (.fork (.fork (leaf 62129856946257) (leaf 62129856913489)) (.fork (leaf 62129722695761) (leaf 911196409186092209084383756336)))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (leaf 65428794531939))) (.fork (.fork (leaf 67627683438643) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 66528306045013)))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 69827109511283) (leaf 66528440377431))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440148023)))))) (.fork (.fork (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 66528440295513) (leaf 66528440295481))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (leaf 4276601))) (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827243696219)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (leaf 137997233119339))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 4268551) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 4325759) (leaf 4358527))) (.fork (.fork (leaf 4391295) (leaf 70927023808625)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743041) (leaf 70926621089857)))))) (.fork (.fork (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4571523) (leaf 108311090339971)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 4505989) (.fork (leaf 4538757) (leaf 78624276406403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4407687)) (.fork (leaf 4473223) (leaf 4505991))) (.fork (.fork (leaf 4571527) (leaf 84122371432583)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703)))))) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 88520954880137))) (.fork (.fork (leaf 101716168220809) (leaf 128106594902153)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 113810124972175)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406))) (.fork (.fork (leaf 131405532487823) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 79724190703633) (leaf 114908697059345)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 99516339658901)) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)))) (.fork (.fork (.fork (leaf 134704470073493) (leaf 4473237)) (.fork (leaf 4522389) (leaf 100615985504407))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 101717107744919) (leaf 119311441272983)))))) (.fork (.fork (.fork (.fork (leaf 101715631349909) (leaf 119307280490633)) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352))))) (.fork (.fork (.fork (leaf 123709622067353) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4473241))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 87421711769627) (.fork (leaf 120407060602907) (leaf 120407194820635)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 4571547) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (leaf 87421577519247)))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (.fork (leaf 88521223381137) (leaf 123705863938201)) (.fork (leaf 123705863938193) (.fork (leaf 123705863905425) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 100617059360903) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 101717107876007) (leaf 105015642808487)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 101716168335525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 4571561))) (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))))) (.fork (.fork (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))))) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493))) (.fork (.fork (leaf 4489645) (leaf 4555181)) (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 131403384971431))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (leaf 4489647)))) (.fork (.fork (.fork (leaf 4571567) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833321) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)))))) (.fork (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 100617327796375) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714710)) (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 101717107875993))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101716973658265) (leaf 103916399665325)) (.fork (leaf 139100905971885) (leaf 105015911309487))) (.fork (.fork (leaf 105015642808479) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 1119166712108040132263515553860)))))) (.fork (.fork (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 1119166712108040133912984830020)) (.fork (leaf 114912724066501) (leaf 119311307448517))) (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4587973) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 119311441666247) (.fork (leaf 4587975) (leaf 128106595147973)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311039013061) (leaf 128107132035269)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))) (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))))) (.fork (.fork (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4407755)) (.fork (leaf 4489675) (leaf 4587979))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 1138976170883411369896697167948) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4506061) (leaf 4587981))) (.fork (.fork (leaf 122609439695047) (leaf 131406606491851)) (.fork (leaf 122609439694991) (.fork (leaf 131405532717199) (leaf 122609439662223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)) (.fork (leaf 4407759) (leaf 4489679)))) (.fork (.fork (.fork (leaf 4587983) (leaf 123709085573325)) (.fork (leaf 114912858316945) (leaf 123709085573321))) (.fork (.fork (leaf 114912858284177) (leaf 123709085573265)) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881)))))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 1153833264669805403740172337234) (leaf 4407763))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4522453) (leaf 4587989))) (.fork (.fork (leaf 122609976533143) (leaf 119311441764553)) (.fork (leaf 123709622509769) (.fork (leaf 123709622509721) (leaf 119311441666201))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 119311307448473) (leaf 123709622395033))) (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 138003407790235) (leaf 123709890977997)))) (.fork (.fork (.fork (leaf 139103322218715) (leaf 139103053766861)) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717709) (leaf 121510330736797)))))) (.fork (.fork (.fork (.fork (leaf 141304224555229) (leaf 123710025195727)) (.fork (leaf 123710025162959) (leaf 123710025097375))) (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)) (.fork (leaf 4489695) (leaf 123710025212121)))) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 127008962797667) (leaf 127008828317795))) (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (leaf 134705812644067))) (.fork (.fork (leaf 128108474425541) (leaf 128108608643239)) (.fork (leaf 127008828350631) (.fork (leaf 1203352075904991068102371623014) (leaf 4555239)))))) (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 128108474212521)) (.fork (leaf 132506789159081) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 129207851638955) (leaf 130307900154029)) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (.fork (leaf 131407411798191) (leaf 131407143362735)) (.fork (leaf 4530727) (.fork (leaf 138005152948451) (leaf 138005018599635)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104664576181) (leaf 139104664330421)) (.fork (leaf 1238016210762704572061983604852) (leaf 4473333))) (.fork (.fork (leaf 1242968575382764907674482425974) (leaf 4407799)) (.fork (leaf 4497955) (leaf 139105067229403)))) (.fork (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (leaf 139105067163835))) (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 139105067180253) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751841)) (.fork (leaf 141304224686305) (leaf 141304224555201))) (.fork (.fork (leaf 1267728283084220674327277207680) (leaf 4489729)) (.fork (leaf 4522497) (.fork (leaf 4588033) (leaf 1089541))))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1351717))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1548349))) (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (.fork (leaf 1663051) (leaf 1679437)) (.fork (leaf 1695823) (leaf 1712209))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1794139) (.fork (leaf 1810525) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 1892455)) (.fork (leaf 1908841) (leaf 1925227))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 2007157) (leaf 2023543))))) (.fork (.fork (.fork (leaf 2039929) (leaf 2105473)) (.fork (leaf 84122370514961) (leaf 137998441078801))) (.fork (.fork (leaf 96217535471641) (leaf 99516070404121)) (.fork (leaf 117110135758901) (.fork (leaf 138000991215671) (leaf 9663807499)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12080734260))) (.fork (.fork (leaf 12214951990) (leaf 13422362635)) (.fork (leaf 13422911560) (leaf 16912572540)))) (.fork (.fork (.fork (leaf 9866182672) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664225296) (.fork (leaf 109960827043856) (leaf 112159850332176)))))) (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (leaf 138548129792016))) (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 13422977096)))) (.fork (.fork (.fork (leaf 14228283476) (leaf 16912638076)) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 13422362659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13825761358)) (.fork (leaf 14228414548) (leaf 14362632278))) (.fork (.fork (leaf 16912769148) (leaf 98967723868206)) (.fork (leaf 100067235512366) (leaf 11677491246)))) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 138550545711156) (.fork (leaf 12214362166) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (leaf 116560447045686))) (.fork (.fork (leaf 117659958689846) (leaf 138550679928886)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16913031292) (leaf 112163608428616)) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (.fork (leaf 117661166649416) (leaf 138551887888456)) (.fork (leaf 113263388508236) (leaf 116561923440716)))) (.fork (.fork (.fork (leaf 117661435084876) (leaf 138552156323916)) (.fork (leaf 116562057658446) (leaf 138552290541646))) (.fork (.fork (leaf 138552693194836) (leaf 138552827412566)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2629643)))))) (.fork (.fork (.fork (.fork (leaf 2629771) (leaf 3022859)) (.fork (leaf 3022987) (leaf 3088395))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3350667) (.fork (leaf 3481611) (leaf 3481739))))) (.fork (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3743883) (leaf 3776523))) (.fork (.fork (leaf 3776651) (leaf 3940363)) (.fork (leaf 3940491) (.fork (leaf 20335165456) (leaf 20737818640))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543125008) (leaf 22885302288)) (.fork (leaf 24764350480) (leaf 25301221392))) (.fork (.fork (leaf 25703874576) (leaf 27448705040)) (.fork (leaf 28522446864) (leaf 28925100048)))) (.fork (.fork (.fork (leaf 29327753232) (leaf 30669930512)) (.fork (leaf 30938365968) (leaf 32280543248))) (.fork (.fork (leaf 2547859) (leaf 2629779)) (.fork (leaf 3088531) (.fork (leaf 3285139) (leaf 3350675)))))) (.fork (.fork (.fork (.fork (leaf 3481747) (leaf 3580051)) (.fork (leaf 3596435) (leaf 3842195))) (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 3022883))))) (.fork (.fork (.fork (leaf 3023011) (leaf 3088419)) (.fork (leaf 3137699) (leaf 3285027))) (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3530915))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3580067) (leaf 3743907)) (.fork (leaf 3776547) (leaf 3776675))) (.fork (.fork (leaf 3842211) (leaf 3940515)) (.fork (leaf 18322145326) (leaf 21543370798)))) (.fork (.fork (.fork (leaf 22348677166) (leaf 22482894894)) (.fork (leaf 23019765806) (leaf 24764596270))) (.fork (.fork (leaf 25301467182) (leaf 26912079918)) (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 29327999022)))))) (.fork (.fork (.fork (.fork (leaf 30670176302) (leaf 30938611758)) (.fork (leaf 31072829486) (leaf 31475482670))) (.fork (.fork (leaf 32280789038) (leaf 18322194484)) (.fork (leaf 20335460404) (leaf 21543419956)))) (.fork (.fork (.fork (leaf 22348726324) (leaf 22482944052)) (.fork (leaf 23019814964) (leaf 24764645428))) (.fork (.fork (leaf 25301516340) (leaf 25704169524)) (.fork (leaf 26912129076) (.fork (leaf 27448999988) (leaf 28522741812))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28925394996) (leaf 30670225460)) (.fork (leaf 30938660916) (leaf 31072878644))) (.fork (.fork (leaf 32280838196) (leaf 18322210870)) (.fork (leaf 20335476790) (leaf 20738129974)))) (.fork (.fork (.fork (leaf 21543436342) (leaf 22348742710)) (.fork (leaf 24764661814) (leaf 25301532726))) (.fork (.fork (leaf 25704185910) (leaf 26912145462)) (.fork (leaf 27449016374) (.fork (leaf 28522758198) (leaf 29328064566)))))) (.fork (.fork (.fork (.fork (leaf 30670241846) (leaf 30938677302)) (.fork (leaf 31072895030) (leaf 32280854582))) (.fork (.fork (leaf 2236611) (leaf 2482371)) (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2728003))))) (.fork (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3088451) (leaf 3285059))) (.fork (.fork (leaf 3285187) (leaf 3350723)) (.fork (leaf 3481667) (.fork (leaf 3481795) (leaf 3530947)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3580099) (leaf 3743939)) (.fork (leaf 3776579) (leaf 3776707))) (.fork (.fork (leaf 3940547) (leaf 18322358344)) (.fork (leaf 20335624264) (leaf 20872495176)))) (.fork (.fork (.fork (leaf 21543583816) (leaf 22348890184)) (.fork (leaf 24764809288) (leaf 25301680200))) (.fork (.fork (leaf 25704333384) (leaf 26912292936)) (.fork (leaf 28522905672) (.fork (leaf 28925558856) (leaf 29328212040)))))) (.fork (.fork (.fork (.fork (leaf 30938824776) (leaf 32281002056)) (.fork (leaf 20335657036) (leaf 21543616588))) (.fork (.fork (leaf 24764842060) (leaf 25301712972)) (.fork (leaf 25704366156) (.fork (leaf 26912325708) (leaf 27449196620))))) (.fork (.fork (.fork (leaf 28522938444) (leaf 28925591628)) (.fork (leaf 29328244812) (leaf 32281034828))) (.fork (.fork (leaf 18322407502) (leaf 20335673422)) (.fork (leaf 20872544334) (.fork (leaf 21543632974) (leaf 24764858446))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25301729358) (leaf 25704382542)) (.fork (leaf 26912342094) (leaf 27449213006))) (.fork (.fork (leaf 28522954830) (leaf 30938873934)) (.fork (leaf 32281051214) (leaf 18322456660)))) (.fork (.fork (.fork (leaf 21543682132) (leaf 24764907604)) (.fork (leaf 26912391252) (leaf 28523003988))) (.fork (.fork (leaf 30938923092) (leaf 32281100372)) (.fork (leaf 18322473046) (.fork (leaf 21543698518) (leaf 24764923990)))))) (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 27449278550)) (.fork (leaf 28523020374) (leaf 30938939478))) (.fork (.fork (leaf 32281116758) (leaf 20336050300)) (.fork (leaf 20738703484) (.fork (leaf 21544009852) (leaf 22483533948))))) (.fork (.fork (.fork (leaf 24765235324) (leaf 25302106236)) (.fork (leaf 25704759420) (leaf 26912718972))) (.fork (.fork (leaf 27449589884) (leaf 28523331708)) (.fork (leaf 30670815356) (.fork (leaf 30939250812) (leaf 32281428092))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,513829190448619188720340996,304679413863248780078780421,244597423605448176702958263867608043531,249914984625695158228834904699001540622,1644360053834124907879560590187592116539407,200727545178449032575217684647669960722,43974660955555465882030788471492628,180786690887054981592196098807461842965,43567507215594198805125342282715163,180786690887057399296261342489443831837,206045106109574001498458168018311352350,24502874215652749248897149037776927,4536095224758256227553485590561,1644360053834124851059899494347431228936226,13470597561010530488816491844017154292746227747,22068687851214777970012097658523695,43567269502090665129625028923592754,4753999269073820604872522731571,3169205089899514502266808700980,139864739893,140940972087,145237708856,3644650234838908657026756775995,281815159004971260743622292214492958781,3644650234838908665822849798206,271179793743935201530920368754601496639,24989711405599679413259709092335681,42269670743487100654289191162679363,139865002054,149533528135,146311647307,146312695884,281811264772426257750606996552715341902,3644632100508856551023087980625,1287211731688800043706501192404475069912759643485245523,3288099320137791868688260272212,3288099321908733349556975439957,3723878398533872701730916634712,3268289863133344097525284802649,26854801702185222375792807223038043,304675872088281061843701852,212692057929625910616795628322530791534,39674790119581311752153971198857339,212692057483959033993285395959386706064,3169281252668872079474821173417,25962752021863400093065534578921646,265862476112590165051119559366939250864,265862232723678548598829126245079847090,34401264525765547754731697400451360,34887626399937359663897843822203242,265862476172014914599720371987679809899,26936109646286007343011323707789676,220668399459944399538034935507264639343,43162096766047774152942870219264368,24989711368122979023220606944547213,751328401830199965595201289394025873053751355124289943,220668398865760987745790957904384790937,43242750948432238402841872903016859,144701559205,29858083935000943687662457752916391,285803329997958015855437189731939979689,271180037251692689122488069898568995242,271179793743935201531046476141237637547,24527862362235374034669519807638843378450822817202469269501761300133810634321178530220,3038587986444838255141040999942721412776513334407483661266994576188742263530328493,2860731334725874735566098619793442774638625379841363532983623906997143184826700206,28291909334480145187288398359223012492119704449850625357654478945801781056195418919343,3723878398533908730527130325426,265862476172014914599720371986606068147,22068687928586473165191941049422260,1644360053834124907879560590187592115753402,265862395022569459364472591800288678331,265862475835286759219624245176182510013,2341300877963929563555027474510490168103358,4575694797429831507103958143425,38944454997077333360948870497735108,25962752089563983969351706162401735,289791500535351403257753963260164870601,8077654426811053361083620121349143698016035702718695100395786182508853355505942459886760315064779,2911758289621937579575088452044,916774617594864776976464053501469338542296392164885694258801704822421988738581459674860884430,180786691213871151963536491380830638544,289791500822561956476607493682885169617,38944762046103104066176506045403603,311059879228909325849004238567654429140,311059148824479106845913790120268009941,34887794776707811614253449079099863,244597423595537402833829644264231375320,244597423605431251003163465779297948122,25962752089563983807211123655053788,4536095224758220198756466627037,281815158995077412869076037362729095646,122047429718497046194311240301905140033911867412963,42594189297145527381072347183256037,281815565128544398711162796566763540967,1436882652777240755006518861403308739207581226020245994,2504646385162247045344412018594736892187117,4575714140242945341170752360942,249914984625687903935524994637622907376,244587769029903480873579303445681705459,29856974723800339286011030179058164,244588337076025290608459886472533021173,4127959959339063178281659479728523238184812092022133865831447706379744475606159862,200727545010123037155373195676716569079,206045106198739534249954757431967027705,41945152189828673927506035142103546,10544766670265815057580245487241964792448763014180277588476,38032207387575934365326656611759540163009741585453301105245880365498507981898727900287799881112602074931575132669,37321971173552990790660860997407230,3268289863133308068728265839103]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 464994184124658970725532358531984984721161411555196294528227944766210874313936374211273040311122212691501899859383045850081217814749620656722918560678037258525479323274726597599337348595807234390438909521251627958841142550145185982933376668069860018843463043612539374507982736538745190446734452241834598098502371340035728397198659873103903128292662997899666749952273126251566517907383590414410568397838740332118678080018008006163417854180110948207234820607192706986949596526221127865094865869562513759565922584171322559193955403274225804391983960953615004468911577310672302172972788539937344977562605819617119637023102020731297322377723010335443368077077745169213390809359822270508982424290865520264341714347253924574812605836190454699024942400866538657933966584554609892285985616478821756378397428253383001065458589939604907353558111137258973185350510310287242243455228095823601016609037976776085219434147342827017456574247929751093870342667672717541169139140852952423088080217152036583603082200110229864074280985285953161765332844790641139931834873862847728581197517568153317110377821606591472761657421423902951211008537583729811762290176751401258110493780911494787943305183753917746739656067282717481899246877219204125614343269954076383089112202171944318550637115128588330758197654968894111551882423855840609836662229614795135149033726898410331547150948040009501653955815517297717199660878455262605385993297746661928084104585872575865683065244685810003255564606837364432518603682974821066259716325319207460736506664056880861047201461497668390853253923954123440315323890681548823790422454591356548018299709266913416021891459512841123708313496514582162659910888424443083509655555812507589294817404536744868224230780578237865970385978257155713505733697590444213526977429577030734278115128560602195044638981819878880522583374365241160947886368536251466841553749579898912123526941680396312676941671427604436054402507853082110659694889447292991045635508659467665429499097348561305387932808619116699487915760419603586417777403890570798885465088739604822686746519480013302876321354135940411200942185420261973655579662246664926662008233148655547058265189173552681232801595089423187782765517132361055802250235324514012379643839527088031769057359953962606890714026737813051341111444505258332007473414416796813345580063940767489590142737721623666050378281798048173965450972664699233205065035645175788926752091587616789684864535219910621511450890769789513761104241323644664733933373400825568004503353541679104083533413874796926510355567689103100287718524864231445899395203131002933304762324621360724064265451400782491298615762132570055514787631596337781595954210350402197963783760448059045815862872773826024643432635856177135401545686907930647943222492393902361791452960373279904046110607523614485104856798405748027409989425410998279024197537318162522296798824723538857183704437930458696264954365660094994718415422000174729049729097141213973371310193428744210523821447082791798753381459296560982836785303691750969045700150652739617370735900651399092363235345951134258330799269123375496138274223514577893473864717488064656500708999588486886673573264836904611301213535952689257866043807332327754814176651367179579348606543056104381988619948541594452860948116288922665863920405203814030938337559269240585165641793880943092815256453500509452870916162544803010937104484186851926)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [34400779250852148744550678072136193,200727545010068633427437175704557556228,4068674409649557286224791135404075029363937859873325897043245423367692953230512646,2911758290802529200292499755527,4476666848432088471460024291849,1644360053834689409746400777396955475513866,2674044785497858175912212894219,24502874109260193320881697697501709,24502874146735860711267074377716238,265862475865002157194043504385235358235,25962752089563983933327306921513501,206045106109543777467506061348937241125,25962752096817538833002882751959592,42837340469862738669863241236419117,43486615319706200879726026239840815,4061263718588814893122019939539453014936593838974421122863483958146631024510243380,4090906493433567839150454111701677119347030955048825107257585099652656785698066997,45110475893359959425771834543510071,45434994447018386152554990564086328,138791064121,138791326266,138792374843,138790015549,138790801982,138791850559,138791981632,138792112705,138793685570,41944676733798531495709248820712003,41944914447302065171209562179834436,139865526853,139865788998,42269433000960491897992718200410696,145237447241,145238626891,145238757964,145238889037,145239282254,145240068687,4009388859960051394167922791079626820543063627724517928255043140355641430854865488,4009388862610497237572260138255560832218328885844214150173806960511085942431552081,146312172115,146312434260,4039031634804804340196356963241850924953500743798921912649144281861667192042689109,44218049870799285927118155486925398,140938809943,142013207128,142014452313,143087342170,143085048411,143084982877,143085572702,143086752351,143086948960,143087014497,143087080034,43242988661935772078342186262139491,144159773284,144158724710,144160363112,147384472169,147385389674,147386438251,147384996460,147386045037,147385913966,147387486831,147384341106,147387093619,148457951860,148458738293,148459786870,148459917943,4098317184494310232253225307566299133774374975947729881437346564873718714418336378,149531955835,149531693692,149534315133,150605435519,150606221952,150606418561,4157602734183816124310093651890747342595249208096537850225548847885770236793983619,43243404621879115461828206064210565,43567923175537542188611362084786822,41945350216704183943947613135671943,42269611266746657269405941041074824,43567685481380364176538565123379849,44542112777886345611356556604084874,44866631331544772338139712624661131,45191149885203199064922868645237388,43893095480028267547037878207058573,44542132587345121000604190248211086,44866651141003547727387346268787343,45515688248320401180953658309939856,44461220852975272587126889360790161,44461379309302662587322272380752530,45110416416619516040888584421905043,44217990394058842542234905365320340,45110515512277215038283743703011989,25963197756440607443559670334100118,2994123823515060306966494117143413498346047707178035799499726721207740555947414167,37159692081219635016118158491751064,28291909336290169631137137718577089083351858645165023016019763254571891499264168432281,37159692081219339868212979138925211,32291636424574613711617968346075804,3169281252668908119266956415645,3169281252668872081673844429470,2852329912262680086762054226592,4971874301531059630697929708193,3723878398533908730527935632034,3723878398533872701730916668067,3723878398533908756916214698660,5070913132336882697309108834981,4952064843050818288247934423718,3723878398533908756920510714536,3644650234838872628229737812649,2674044787859293618926168249002,4753961791930654664802058637995,4753999269073784576075503768236,3941850147122770305940413682350,3307908778618033211142551573167,3723878398533908756920509665969,216680227991626146631373964474400740018,4575694797429831507103957062323,4575714142308998702820923478708,215350837716757361802056456785755214517,3288099321908733349558586053303,3288099321908679299764377227960,4555904683533645479585176228538,4753999269073820613670763238075,4575714142308998702820921643708,4575714142308998702819847901885,4833217762395335503453115126462,3446574990340905884941785371328,4734189810298395324043813130945,3169281252668908119269104423618,3644650234838908665829293298371,3644650234838908665829292249796,3307908780684086572791647113925,3307908780684086572792722690758,4555904683533645479586786841287,4476666848432160529054062219978,4476666848432160535651939324619,26936159182022499016046890506031821,29856974740725743464459209144701646,305742966938750860027394045238614332111,29856964829951874714095794441851600,4555904684271605314527447880401,34401264525766285732600836907078354,30506011848043778176238358955201235,244597423605431251003163463579737821910,929001311244152573382006011832128042649365256392137920767823602464740364724147585635363066583,916768649715938931212223930076406073259403191681228545874602137480536023803398525656423142104,1287202962678927056298359362745851655836206944544625369,175400714450346771851381695739424308123924785664730,265862475865004575045682733644121641692,30506011848043777960030395153748704,35374939035030261663501614721929954,29856964820279139505146324918506214,38944454997077481061004461380473575,38944771949623418457329287430148840,110351135219786967002090143837739316239421160329961,354249240763109628732862861254829871850,2341300877963929563555027906908830953804523,265862394982955378107340423002442961644,1644360053833649480873969609304776561332974,4009388860733330071031895488709206634383112821132687118299633463457172656464597752,27098557114181036642074973939634937,1436854154298139629546716322587525752193271838808150779,18057492934919526360006587175960367419847341084540365446037320486884080442657033991364043796124415,25513157721147634890832986995585722050992880147189117816738565,265862395022569459364706811967606887176,30506011840787713996911619969028873,303081428020921273522829946884962128650,36997413005813602061590891610772236,37484250257423127868046414793085709,265863855375867962913309200399693517582,37321812696675042628810070742700816,96427563187681249660379117067344543429179911622976408907059989,3479275619725248328983523385117586881175982872,244591987919657472651178308204752179993,38944762012251852933385782236812058,253903155390880393487528392234463105819,38944762046103104066194100110496540,212690516020836410021178806148493480733,353584951541336113086410922290035364639,30506011840787713996916018015605536,272548494638779922403655703696608343851927062813429895889913537449105674447337102513541921,2341268975356205881830385713793776831861538,33330580770183872209623153320211700478084734439971250845346579770215804313696549999395,33270079911962427975206838584460642929807320265055620643432510006228863258093377819429,30506011840787713978897221459546918,106066052055253374378616006709090222466923001871917217854329640,37159692087263968966286125012456233,253903155390880393487528392235268412202,38944762046103104012139907586724651,3288235946907562943266064569132,350926170773647339050603343604129010477,3644650234838800511252675728177,924926243066458897930176159658414335211220395809064761779594390793230176724628396706102514485,937148458620834864475866348422623167802237029902404394499032182900747757343931905048680076086,929000315808411228078121384790299203714564222025025535942575314227834686436276716833414058808,25962752021863695313050305719440185,25962752096817538851017283140588346,212686865177187307444816908431369081659,281815159004980933183323050757386933052,8141604095638547892120304075643675190909192072249525736258,3211666673355196804509224523548354820213674820,4157602734183816124310093651890749900401547721354243366883368917530836068180693830,200727544564406592507241439458740343624,26286993318060046824709804441834314,265862475865002155865607695309296112459,36997412994932088985341109347816269,3288099320875715681430851162958,43486476661956663344217073532375887,32453885830526723783090145503744849,37322139533397595678552304642298708,34238985495089327422093531833013077,37159860451945310204367207345001303,4098317184494310232253225307566301691580673489205435398095166634518784545805046617,4090906493765107804682102088499604283634971666971644108399827356619054256697381723,937148459835180801383977005282482856114617780077793487151259308496321350931289344487709741917,281815159004974888111430989679873495902,25962752021863400093087530986476383,32453905642403350847595833979310944,265862476172013705378482625205320029025,37322139518890485843187749662102371,281815159173344405303593612030386639716,303082807254484882779267842521732223846,253903155390880393044860577660962050919,29856974740725743986881163159966570,7405832655303098032860191660972618321080153553078332101483,3308045405389407639758153683820,353595011675925481313622101479824364397,47489730822237565450709589855320293242477733425583309436134607643176473460,37321971167507623768772758745551733,285803329839493228493781202322612228982,29856826164950110498593756398719864,150115300841161733656350409983963311706904938156959334827351521489131407367280327824141664575162684281,273044117713810443408362291041825508559808128069553762238964304178601293006577047216329594,37484250253796350409202527539336059,66172145064435651689254878493838191801681261559626436244113240877018231455342089698304280809962738557,3723878398533350242383841366911,25962752021863252519134941309997953,14808299225092788278620647887978696838375117699,212690516020836418285482280756957942660,134470283546630348015702813886870229444198434116488,29856974723799896564157659196330890,200727545010072261828227523482348884876,200727545010089187232423986059018802061,13470597561009151245369914159803558368532534158,25962128096456232452716146101064591,23366871025125746707152700604683153,26449272401930183902095358774317970,7510217673802820089884113827856987370119360459394561724759527118088462276695529961166574751847316,496664356646674473416112199146005252624235459458976988607388959117787859784598,99062616983,446096283949101959950209946,4009548077506018891944749839751652674105766498369183234227109125894264326412571547,138253991962742876746046859520825103261,953445742960210876007911240160571786443709872117769086515034731496813888492436517447758255006,4009388859960051394167922791079629378349362140982223444912863210000707262241575840,4157602736834261967714431072623473429372295389612461156714762683612553651273601954,236968727547448260767086522290024252662352056466834517009813836711,289791500535351403996074101564446774185,33269872382680123878972939966234915140411208797650478373256135895999407514022371922863,180791640716103037802978328794078909361,3644641772358171363418626855859,2308629782487594929597147442570224400077748,2308629782487614741473922008970908514128821,285803329829580036330057194135986017207,121319087369427989526499044688662689905019254313913,4068674409649557286225393908816164519212882451655712885909864970267602303180870586,18324491314410004600463809400676368243938249411616639296254476987283741856576618747164309903905725,4157602734957094801174066349520327156435298401504707040270139170987301462403716031,18324491314409640172189868007957894674225736089287143983420660410291761468176187144294115340194753,25962752096817538851017280993006531,212686865177196978851373818865549480900,200727545634048443732645679314963469254,993845963730354090201080174089524756296421469681980359,265862394982954168886535065768265520072,25962752096817538850997489246409674,157129178440825475785569305188822543174088672089036,30506011840789780536655439535543245,281811264772427466086040704641112740815,281815889340088927395115333149443494866,22068687852419423748623281525494740,34400957516636542958292661924271061,354244615769565360657607717522465985495,916771633655401854094343991785646596328062678884149415163836182951719185396402289947756991449,3723869935610413561348873786331,10544838494668279926678850064167302132531156920257446417373,29856964829951874786206165037913054,1287202962679106736687261877917840783126101621098419167,37322139546697403061859105378800609,244591987919657472651088141645614846946,16415090826825700055800632573809323406120719331,4642603440866202925454914137177678241119282924335422931694518467466090202980561654525195385068060806487479268,265862475865004573717246933364547752933,271175493397689143943090824959410082791,3723878398533908730527935534057,3644650234838872628229469377515,25962742186043669632272908510729196,25962752089563983933305310782460909,289792230989307687936742755783931466734,25962682755250377395114879172908015,37321961263987309521768161523143665,200727545178490136053102600837240394738,2957070352971321810158509679320671113972546007083176482264452616891726908687127539,289786957275600183955413381805773591541,350936555684355638941192705867319153655,281815159173344405303521543444453659640,25962742176372263093350481607529465,29856964820279139559226904380085242,29856974740725743986942745207378939,29856964829951874786153388748280828,25962742176372263093370273354126333,212690516010915964745421141548668556287]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 278985645563282936094339470299681752927080648255699923524608033271532845825732752936706746711465592242635058285046458801500795676362409654359253790953957656895330019438753009567084841178114241105038496916622321719648836651129464497290799696835723047103640386927676097937720232892282211311101320636008622602182652784678258968193669974965027851915185025765495496687566775316587486071395601177854795490446014090111661548672684301448133107226379719459930075146084889210773096502156398997595681988075747703956857403110005632172183229641216886756589737976029317408027450288488885403257421350164137154679383808077626420458848971113431762686925313578970910708966580545411764259370368613416339994889630389047636673343695722823401886624382264846696725211405255676378331931433327368381640802219517099448564678350430958971643494592401483138981308196712023650711735284772606709207752618076786089270582384962265798999606912986851496813233018474238538266724416722670364159869470818897061246302142567479610650090246097636152769193501488260523470792504322232219833348122181416147293903211096260065537804751392612303162627799246530869226294443824785973968467640023148466875882430849839826333313188712073703684037466912640750211850222399513385862475211496199611795047043352232513811192261863326581978702677022552123147880362786923178994912951086354414809144375162430784982770861201358980479443227900612664740488324435221408449637225646180464952702479930515879340254710756301941858447781030595656361773474512724877348581677733258773407041800580573958021171707547175121693495874009123431484789231924824373022225251400510043635036461934376167320241018491537076971897886547981864107002814692922264829358069753149305435483703541585154667103798886887958056903445287652915786736139013940003989338174321443034814826732995466790023562958825606254955347641091555996880648803025590891337987197506515404510220843445253532463387650886560910709494518844455851146041769065830650616989227612222587554053218334142629811877701822162581120984672091951140905820661489281704522009712923672293397054135583281879728672255115519628726453242312062248498336919328381973469359296982084264609298232118772772854101878891201507091214455963945824280343486011778615300786148341916636896814875730281523830040195902555012433611733115067658505602998061594513697874403197303818909178628619701902111911876428545728639285396186787652450936910488013490308744473063361244743050764662439771369166782365688824647595049588885669788255100285074400767934691531275019348971936713308139677754388469112781112199629192496745696635567744311296952130893302974694722962940949054891695764577784797280287057555818638181848130255879210173235533104976622182114431403442468624093325237317936086292744066406168059243712708415477663351171979903986169028120594966128136304710316705432304440932501966908371261890967540437519119880886981422428279042093192316851433292290731509397744456455538876109217286686007884419165060253596359203522975723567603663472324975154314707019368465823516125760292091586348648114787088394621197667288234765174638462942527525498305237742172928094201776214371414318608255621563775390324206995516624522051697378324043026299334697954375646970904270486777119881373106335947644467079647639820189366776277751804814345368894782597070603738487538204269053537317895084021681604134855967639346428014048597979462787144485194727301311694249246122036702815841178181887270516616557946390215781653254994971566313757131007629696035029694093768119491678266968978064606356712771873130552163098772696267715677276641547555727177875970228386573715021926957697057143100343608980982799320944808006925225282947743169922100585916193362251767387407551400788785120619454108759086487267549911981058255717955240498713789451049518936171536048932545082232069319847927524215549946865747505607059874988674062996002879508130259475120585168093533477807986981050093855795333082338074606496417169628718419240367887526457636829301495543365008253200095462337336657519991227353921901353620784624691656113585114864226137486667660142067679354777106042121876948586432184188022285956088208366170466361206975043677665440316056573361709181890722740957755043627108348753073822182922801738385898761124706218306171841869542886347672681830159996577553554832034506462783430231863065132550923842115314901365261755660124474)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [206045106109574001941288112178397484032,25962752079892577412450068075025409,25962752096817538760938691644265475,507519865012672866737071978990569743985479520521380791486088107618529715688453,212690516010925636152086164764332397574,2308629782568744379888528690664498496017418,212690515951494842859830994535776785420,566724052840112661798695573364233715145180495408466201312198581751976024803865933621343925156855170733069,455767690506018993347859473,2693930422095688636439908979732,48260043735465915404166766403171933274477858352138044660750166687533503511,5810238780050539686148380860654943062352925836378225761176961693258779,25962752021862366931282220647486495,2308629783948037364619671061099467362276384,271179956003212031039719917882912281636,271180037271499730046202059476307809317,2308629782568754283408842757536114598482982,29857420400348812579478538015904807,28315135193648142646317009315632168,22068687851210498055109441380160554,303082807254490927555939795688977863723,30506011840789485172573072236778540,26449272401929003310474641363014701,33270079911961544551674449392295851281056948805797706901484072196749802454992731509807,111910235561027701563992178964405038239673241172024968978833268735416995093188296588923952,253903155390880393487528392241174221874,904040344814216246511890287541567807235314452946588723,2308629781919647840565619933301245562065972,281815158975264327168581900466495165494,3724005336778040008700063388729,303082807343626238195071916825347626085,227315350190566762419493051415436924007,3169272790188170816862733472873,289792230989302851790598324310127547498,10544838505994917615988695301111162089145938901406823224433,1287211729547928504647561370817046115738516938911126643,27748455833809861944499745350947959,1125538956478426860066823263979586331579035883639280761,281811021314183953288591506789509633146,34401264523347253393620483181909116,281815158975264327168581929058360890494,271180767418438420582623331999615292585,2308629783948027463517798767140080752792748,271180036964489387983389212711083316397,204715715834678618530095582415434683566,30506011840787713996911622384948439,10691910169163352806344408622477431478374183553507003208921,265862394982954168886372903193915430181,30994037522090575153807239197201703,34888101777375073651259213396514093,2341300877396022094652780702639967132095790,1644360053834293272560606662344696660432175,34887487749443295939819111531877680,281811183622980802515359192178484319537,2373934754001736534557918603079115039446365,265862475835275876673440246468148991327,281811183563557262187635827371307963785,271180036974392908297564157524103140746,271180036954558061341822885191557485965,271179956003212031039557772898600752529,51025800499836967996399512788107941908135405000435999385589156,717521946815716441880821705164445294881978920020289562225969370534,212690516010925636151978058582066206120,212690516010915964745421159140854601129,2341300879343272075559443289259857728181674,153394307911152861247055849041506187026807757803423599660498571669561288838588097116235439189629867439,2308629781919687460694900454526919250286000,281815159173344404860799685675424421298,16415090826825700055800632573953440793757128117,25962762000337853134059480454010294,1862167348761152631928355265468674681443767,30506011848043777960030401059362234,343615741572949244039632369337932780988,37321971167507623768772767603922365,2221511517707547702631205004419073640764862,200727545178482882498184913062997464511,29856974740725743986883362989512128,122688148929,36997412994931793837440328041502147,22068687892318255800852101250422213,57095425069363890417187344412913555579270639580091127578867633221383820744,4536115777825355249546074101193,54455112777958980425162,46934908471438526501386250234986420338492643656254673287259812247865923019,37159692092101738334143883918808524,3453602213902608597550920131662242319745099932271120973635225006481448465404794317,37159692092102476167878035281909198,21905774902143333542426947486848463,21905774882800077508576728058009040,32291636405231357677767748917237201,23853123972658047144816119916893650,26286993318060046896774012997834195,23853123972656866553195402505590228,36672854840491327065958419338991061,36672854840491327065965033857062358,26773830558788059699021958279697879,26773830558788354846927137632523736,3288105366537777359709937374681,3644649025912980896623501022682,25963197755239945819331059543709147,3644632100508784434046025897436,3169280050826692261144004302301,3644650234838854558846250685918,25963197755239945819309065552827871,36672854840491326993900826643240416,29856905399158139755075597758928353,29856974723800044120025480812860898,3723877189607836879129082041827,32453915507237153225034192329905636,30994037522091017821621812698256869,5506654725619777226352996062694,5437272044353652465894066197991,5476886125610784634690838173160,32453905642403350847595833983243753,5427395123654208079483262866922,5516497788721093635854842369515,5120204632899912386988392814060,5358043881839388128300522247661,5556114288125048972284382123502,5437269626206829298261298419183,5476883707463961467058070394352,5318272621038750063339484911089,5278658539781617894542712935922,112906035530573595938742206989552531132760608330136712388264365304270442087260416906630643,24502874092334789106400322591856116,116387419794947616700184477558663548149866927570334257904804824298747825137103544845080053,34400779244806634040597222914266614,25962752096825803082427698349774327,37322139526144040796913117822326264,29856974740725743968868964479964665,29856964829951874786153388479780346,24502874146737336648951355551454715,25962752021862662169265993644676604,29856905399157844589160423312758269,265862475855098636879760462186579236350,265863855375866753692341680591165986303]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 69924185970714496167975907959442339701815718853292054470141072000316418720928964865764760751909890060399481207448829791637877533481483601478002401483199651090944495416945914012687874514944525037650558197344978649897906232674667762958418593674414319852275662479821197414506276863454088531712086553267772173985636815539601032333792450954248022061824910940079260374668674457162590555929859647870276511518162173527879032300603742437065091539547654341787955555298527587382212725862081343329244781372617922667643417309542751554357766542940305433643719188138642065408902362483378740458778051505603615870833770959305684688756094569403176219927514276492769916110522154164176974729185485689251529248019851105635394996068090802059758931166958301810829373207545128973070559113939097443487333689446418886423340064563467545423039847052896112082493042043191992504502470300408917647822080999764391269066955146360968356099302321963827942251414817447486139219311432294169057193032220823813256237274790850859588003783602512886367809113540756710182508540015221491765463499198071610103406702215709780685534671193796833522772987837806290542252644928520458634732854248374577476600870025455819551362502727107375846227949933867455248164166543418549619181633214249092247035753406739844834154719768211589259853484824233515314462727386252983403842186224481709966442500560694614011396024010608476499042101643821698211472219928589725085836530229100049316541910189116622101968293755434620897910670939171385281067070012061995545541193250425724090664398365809322113965855881426056164639238229400384908052496057438414814735494834530836616185820669962454648763954545726892074499485154799798896268818602439129981665517305371697950554931111279814211343514256336092962903207023590658718748719981536751402101724562182210134381316530056485560787340782099704380220925826747866847929152255525593765808205719698317691332219790794124915687605748969069981896660073190566299288963681564829857710216649203191162332529460359197528996827994753200760498315421776435994587407564336035269477016061853811935601756567688172053687448132443162417985400947687427085645100313538796800531186445487097929456721887220374370589776261348268487834982814918366073672287683914765578939447297337324911428626314659525075930939034327345606635776935900521125570072948311773534311020191987644884154763078072951328291021673299178954952214289736716837483683682697865919604373415252778584601027510666833490779166253127844143450514450012418241448808777764532118154427201535902460777147045998663141003109943186677345947191207747205214243170743737512601107379162196754026477547716944646033858744697231999442929895839505076313267096068697789723653775498148863009215729627828355456924154236410085106289776001320197470909652975798623420746331503757310151799667252291104020381647655537563284096803297700205941305127463897379553102509913073746889927020182903928786315796618175348825200593615490919045553229540232880403948024120496799434833582617981259688779685333066217412288453610072337472447587338340794864108753154895277982079678262743638285494855785044616598782876779223671866119468389457593699754109890925239893441903103131349789959133871318706424933497005605680253975903710210911059888477123506396035072613578587291382689999587428360246848787604210338173545571283562847012878083848821719594943579360894125860495895032354888564295526187552266346792715605644020705221094516577550458)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [937149455149505344542477209941073730900740076488845429764914332943365832213293396486780098048,937149455149357108954476014675429696941673026361821925241747457851547990862272370753131517441,265862475855098635551324661907005347330,929001311244152577000508800498259149635958537913635041182510623266007990957197085882648368643,2003795266946496588842850655980383863051780,16414829489969284127477428128339126327112668677,8077654426810992637848495909892322841266825196068060191265653005451858951416760196710381353440774,916774618384133311753431863752073653579023493578437677874162299701030195011905612636872775175,2204283805532168745117991585144709392224938736175103896131864641216307001863630712604126877192,993848156205877428237179536917616913653569662451258889,2236780894666993166639546144307785689674225544898425281353153304121478289070760304939537536522,18724178131388589860155341362571560955048890601131010765805921608012541229527424070229164888167949,21411220025677096173264367155691443862783792654,904032306555553959089378864863612351303845885512193552,87588128273402520507124119655136813270384987553759181552391698,5891118620051991605532381905916001954373837269645847478620272524006931,5729358940049087766764379815393884170332014403110604043733650862511636,55635704398676391728661,37159692092101738298115086899844630,26773830569670458164952863059580440,3644641772358171295239509677593,13782475040351896917350975299229195947307788807994130401020933989056047975922813638170,3169280052007283877461758481947,3169281252668782003083959244316,18324491314410004615313240219665003774234309945168114697726537432948768301643424671918651449021981,1436882662589568637706964861968268543740960822934279710,3114399134420688803989714058994491590768832532048722892319,1644360053833817841930156720039256246130208,37159692092102476203906832300873249,37484250253795317373506799905510947,2204283805106980183486800396218577309178911284898850772787090169087731367730673981349908715044,43893095500582367861899587016168997,44542112798440445962242664922519080,114098214443,3644649025912530536666133599790,388070205934956382462776881,25962128096456084878763556424652338,33103021952493062383989320865027636,1959745991178589513901197812844608151936354953143834900567377014270504687592087632743742314041,200727545039833596032168960623320176186,30506011840789337598651277476894268,271180036964489387983281088936362645053,44542201954304300019425623144568382,5279133646005376947520297604674,2836678226448540278506616363211524785903172,43242770778445114142980012639426117,4565746541103865630145959138887,20563029441731496452859227433214495282460792396,3416662727963101762084527385705016929344233812037474596090020192442259913566623331,244591987919674398055284643804702348901,27988337677293815155208890509708008433263746965010857997969074543202060397743856424575,17757270509598086980851964036701024607236988682102669402149896586468615064635902361323538727114411,269065531726183182026480790406160156352464425418086708935350282164728888830463094759364268,43893184654028370315877685861258925,41948588736767976602444545603507887,271180036964461581656322210144965105329,50911891754472094524233495399702393691325109901610666281635773169889547963,27988456248392531451040965003139063539213638016702468230566959714578122728653557339993,126048801236873841605765409447713067005084707933722379044515922649253173156358140713502121956800042930,101210691507,11304240906384632451283121265296486638894415127824305657800,360837154937990453116386679134892915668353271263543448039764718759724085579343152567222426777588285677599134713884981154245941247]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2668571015190678161872722599108540691259631921269502935724244933708123822701829185811718672276450850907243197385851360183365978787436864493315379373258337343796263090370615636953606540759863220467233341191589419176150805298693949896698075228241472272842930208868164828594414191905796272478390080983455021617516053896458494946442203919866305667772301666649437103318442565859102538900413874486038913278208290403813293622164183540548286363591881931579973667407218521928006380144919110922455805229530304728803994059859503611031178496136904310657439367502599455994281365473073302971715847970654590524434173034480875262118987162692134028763948859332931362929213883808830851010216256685729486711376221760017156776300444314087055993360203693573974825166899399117616067762605012823207153519254175704213345835267964723871172415872221881708034242316785157560302206245185026391533947641079486383078028947911771932352119338243746545225199028520598409296243633221327194189892826554859493076807273889427623432373862990766876776456298979344282282767506961114579911686188472599615104296851653223752791507855254889929501889102214331121992690524656408078968062854649277392560087102792937025969179311848030877972813569576151900602993017052513981392559645567906331721963560216557805781667124391843856932580787229120092927875774480309827199583433557450132752321535457745222863857145198451971896174379075288543216284251247444845032799748285934457303542519185784315753961747194016901610007828667598325621614017944550944342900945693543479412975511440608587294693933695096850463833644862217769582612928276681649111918182658949329039901827312665588572710198708840494715421172358967391292130537436517476566509175078822252087189126432715769944371291645703340442793091363169618682223778973027300669421525617359502897704427968261293418841997742084427163303735990065598091462237012187714636327728525085228898552613710909033746813897281693907396633431143309179769827052567013752697476945359858265075716321200857420440383102741392246470559200738572081003292382326401298429488435431029585719120211214459616990176728685574922914780263931457021024153869126141184195217350861290064223201503654256028464657520607868390990312892582149333639744189807985277004133507641718085856890398994200811030761144911613491569418776984201176406710288230072437729892095085243513846984783867801716525312620222625654555932927422202398414399530425755679586434454352593028375412699238405960978686979293194669397244049828217309593955428932209512649320705323322708883561862539483567710196355148455282146848845005551956682622404977636966476062293133074375790187262006357417640098641272560393230837201896264760881220564458911618067438118580123673604150007066030375420602056818790543064000465188974998133244869070406240743395447262639316325033086849583809793610385790957196368362237067328102301105242161878530389286430799220970693564376699799555119844794877107132734209351273252955174198187469834590388689823234981518484861184102799934371286390)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3179184781248341409571515668611,68035213475583101442180,50910408778015876317822285532038769221758133820335618630998335175034935447,25962682755250377395092883033856152,289786876145961771415217476801295685793,3424283508043183049052058644267091723648570546894391952258230604011682,6214637980057799283068386577603854479484867193579206315252010435483814,1644360053834293267727412465343777556863146,42273107290426403329227701624084653,3416558698879606769986752791962388571667638597970034081861317641505829618332211377,417057295147744819710391253330062627459380080297145933765264209831643002968249,39593719909542588444285720059877564,418003356934534675089247635236190323025819695326010525233020410045,229280098016811312112195909197936485697121816501625118301193491845893799609567769605183683,3416545126622470129279399706942552900656733815159779053228016380739451541062424774,147926181099195332225474634120927145168091296191015688888861499819821505775010429186760144477330348233,418003357817365853840001945597563003982221960126552809436446202063,418003358111640915550491650672483406953530158752841785093873998032,3424283509650415260617704655526102715418270029419151935243754262501585,418008982492881522942579441853093773053333580110167839388244121810,418003358111622956618372128537424520074305741067096252994785908947,418003357817264085095776015432163780975612960894370609051158714580,418008982787132639410243117414602326852342555155462772246887798997,418003357817347894907882423462504117102997542440807277337358112982,3424283507239713955085372813102837043066448010663534515719947379022039,416155872427114486997090767495602192092840310185376957523599760866154409892056,3409148908137696654129234561899643605489379292730554256807007037334817171320346841,3424283509248533719777156595776100753105928152885357342083153944385754,37159692092101738279995128829876443,3424299965499310465031820852124397895866849932135665923218882056952028,304667607748874417678489821,418003356934534675089069185718459112160564086267879587074641500382,418003356934534676551106084490269731199769099534655918673048639711,3409148908137696654129234709019215528614709695131868863236688664733772900946155744,418005768714884692198858259620549225051897935246276599021716117729,36672854840491326939714692990802146,36672854840491326993900825030858979,3424283505632677831111767120608605802066727603368611998006435296581860,3424290092471819400264712677456765091562334381621158977251873251399909,1955783321391538603995743182571528876106892316297530888763910404740707984212342489562217715942,24285243672587235450047245574525251961628376471779610635867332708850001252076373940455,3409148910014971648937736133433098174750343270060619044980193430865000975373179112,3557364593600936112695111242995672385470904440640039022141149415687473281038031081,416155872575402422193517581285661277742546592519628612512461764713753177495786,2964507284251452393092842301644717504987505801112454907899180768394654615948499179,238743082721529465168052516368076970707896291264182862860719416287789363339629980976158956,416155872804561967859839142235192712659818477770145688792990260559113654376685,3409148910014971648937736133433098174215054606563564534382935810403094491441666286,361878330597091248774539556318417850162060197884064691169141963353007332006127,33512920910661657230545395948053110995316903603853762469596386184480804219212180756720,2964507284251452393092842301644717504987456798457532830894931053038352480801921265,16514568103681227089613306723388342799936362834693056418397966488904198579822033901810,3409148910014971658810763624479906350270200104308982170709032631603529401159129331,929001311244152570665478595803948863592643834654696550585085578783688371222526617438821554420,37159692092102476149758077211941109,3409148908027268712580585811019902704089385956560413291706697169350302288053541110,232762696449238452703150658876516310394577899989627455679489899607642091185588424341199095,3409148908137696654129234684499286874760449849773221283723833828877914587968837880,16054312498501012570830819892094686297447144476584102368144061429083004633018639265648189145094393,496667559474904634116826306967097088228862432048786379543350736096883092232442,3379506132851231935322780056307901648490658290034700689734082985969286739393779963,27988241322893399013870936776162329029242886856491172071715885678535516183919982319875,6214637980057799283068386577603854479484867193579206315252010435483911,417073086909540219213016068996357548523963572595913928680072221389734116104457,3416533364611118464888898616457555198779833248078914672006557308821035572312414486,102821304600,30506011840787713942824443169249629,3379506132851231930387672528692796100079515160394104995277923130387584957891746142,1878273505521920943346104166622651990634929397687112905550035653368164823058768024963549075807,303082807343622610384487175481714809184,281815159004974887521045105129060309346,180786691510980388169486601244144474467,4068700647218351349653533179883555962223239517095485357031906094469898001701935460,1481004571746467187767210688394810408147301,2902234423838251931440130062349815307671913,1379979449092836420497403501702750748929731791908084079,281811021304280432974074240026029594992,11304791649892812897838572734233352645114261111402962655613,9486942861498927754246507500591082784335716433636925768739118940174652471335488125007473256964135866659510669,36997413005813602061590875504646542,2510135429249827205772476926737871298533776,30506011848043778176238361639623058,417057295322979535729386141258484857137156581837450234258663657244309876644248,15387285077002103008920487001947273985691284491743131767161205714171946818134600065545546435238386,38097072549724427421479450483482660705147199317440498473847917696298131379861904936532347464873633368048970240743953011939839]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 205363288155732903810594018883237757976215657253963588446835552686234473470990436858832618400939000450051676191557688591829699042347323067567516306721062067714952567121406800246123983807469749760120513517495408181399696774272447716598519278126292214048849492983134268466813495558047199225514447604831418283469191786264101806400134805182354702730601736149231075405270502804143078839743960806359596786303085865634668476895297372673186754337490547112428032857859551530174102429997033167843671848056196112535104808370822367177094578078105632809305263422676103116163052734758612072218082754555614665280327786078822189990278201239968834495613769024546374950136722580247785339607903315544480834637916812791419351075747439650541758627879799942294996733489271471526487694736876747029650177718639383190726859398412663565600333274952813211703422102355449453869526345234917949378396164351982881075303030446838747301296445335073266970507095560792338325792810842335063419029288726583501334197162150635085920827327577716085131391062764675761188866535491606766954460470279415801087651483284183061930303269942161121621344902864710614122558894255706252174179433303594189694369881523627069352346207578087106512201432901285622528876078664783312324270931827560385880090020754790837847835578289586187282132624425491963049675431954590241721479062929404354157598174604748026811119864301360510640326212556244541972260460177851301712915188560559059309435720730458451895159293127276138576142706246995082384741090194679537613167142833798915385687972910907871951311726901856483990752557787631665492623105849252981120384946742894669591085907880526279368841336711335190291285631443411680713630177669383248458379842826186138892602766341593284495782619545448519671464949095707418706577507221446916622263740328806126835332931441098785426291631943307347214490983509490046089750627865397159417121358294037465516406718994068932467365264902944996169393904736503187095341421016570536229955340276022482442470597849675732835097664698120208060533964772499713152727431537987259433887377346607856794037332193587979918107912376857169040886156180245586391507918841540494275368582837306103843507456564059437970240344561537487624134075517621359412308186599043492436770920591888997532528958020690839662858108828475820727500539101176869545145674114774524391796560894734340762048264990939655290125388784027900604182928368576715624693387734219090801184032169376319792017995571818540115582709745328579804069753530982911484759846810633666894038662934153658221302023829882989275442078391192579284574568200786311218152058738369023003481307024627296176353085381389032523752825169665903228466348317235655870389276417796337215141048439584664279220053551950179306321592785250377660178614291751557312056013725580319545588183386303700914368238008365135273312871853443107568082389911680459434437281195616471799705544950928296558750013016199380450726632263625202146482827121409855013457204067189562516244419527544984034047122107238045927248431864027243338575207070398862965687773971407428592967574830418211823992768218916796248405182110212721234832763388168)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [15387285077002224811085944140609320808087862243248841398090491147495656203221558853421925230812074,27988293214942787109579297228837274607927623325086679031423650917589114479099197529003,126052639350814161531892054736421947287215706052945080584319533553911856020620874556101170563456801708,27988293213131658305428650162721741386695308552579385410490642664544388182713506995130,36997412991305459100454209546623932,253903155390880393487528392232583797725,212690516010925636151815924593944468446,1032623221561869611269259712400768592176871063985726100146745618873653900457006461632488109600486505683943,3416533364500933159568441147257885136109503807333671656625246364774109255628757992,2510167995984721410104146277574295030242284,15387285077002224811085944140690203940906234104836290813274622508101385529798390206030604698491885,2204283805106980181677438573943962704758859130928330492195816460562598497858818975600446020590,4650521555840157111830659847982343608011614776695255225947836620970514114112273210680257223293820567731909776933818309631]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 372871232974290746006772571426603807999749086246987638723590363301665984242499738687862612699590489452299668145319492653202276232653830868935970755903315110118299482448512912876171197025408826372531142544983559655614878965467042758100478146195228078295755604711655252754549501501537656039215950655346345882101513757426090372259712370123320782577827729578100256892626168022907711281585303072342745681823337258305343623988917304637633643067841230167785161844667051671777465551285388205272754328709136220524060604168697263868920289848620077784702878580843954254969603700969440505177609926642239370737881154177827359747911160331898732073145443838222953164109257942304523083038663167370956411788306914544720607095926278031399224299328827218007200701491677593087462649958969807520021599536724739465921109783939238606306588251005830102435539192447264877579106762637035086890419505444018359085942978211184722437757765754491894467580335512620222254218294954859352283020152878773386874991591172565459708163135437106476296206197316534872234304455934782145393213909523254163020288221660645593244466969059528291272249733068132645784130468092379538652278798439867201032940163132235711742556131231809919164046387014507506324596288483674467819373500940380996129279639525089750975624233815465835934314520934561887542526765023360321918887846564925995749435308665286600700747048972891590693519764766284537192997746093797903291023869585715058158341568552313744388819091260260188441362928453039917524379819300404013431115102196615387541683501898139903316673952430792858652861758352921034377417363358931618582877097090066984205883359370888566045033536079645018395940315010418886892562554847371692829472067880521201233780066930435549297765939641737036471233245098172980457561457329204472758152334095069391410139222594030843280681338124071213829867716893718535598063539862453810365589735044513134441082802472525084030019040560252552382579984751997406343149095579253892726985669915098082469282496640153253344239220777468930673814363280867814333723689016353607371624241967610154466182028357371424408643227991981137161901385619766647703133276209568658594583507752871909971394734795220713992436498837604343149328283832092129306672168769941378632418655782344066917174799363267313679600127093708116578936910509322627450988390514931332460801150552649071110896565227676980961165804960110103189596440125725869785074627257616989525507386917631530151029129452888466082006509291692187005691406117265498066000414446510519490866928027901885505805651126630128242170998579544140234738023767336355660837279318643289667719986414768347479187725508709259915541351790907499011257006745950143087720928342306737680632385676991053530370536034320873309215790507839279418476457747939035832310221246411280566235533007728636050091609313020)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2874765256281929142365813836708087888944188,364890367446768142612498218911770254430,30506011840789780320482649636117662,66696020751470984332238641286424865389959195665997090630245539,18323798718694966738496243617350414724498811628517068265286565080140721452916258949086681180150971,232762696449238452703150658876516506565985598465972857850813007151517432739779702024314065,227315350220280950139801021908056218834,36997412993723310739679069849525460,27684914240317292000695760022202025446518403313637240104825848710149043601563014405423,29856974723800044570458016686972208,30506011848043777960028193713593649,29856905399157844156814854253354291,412537369732816397752229708414805750426314572668612994379491595375665506164037,271177440786321753299694849295800606023,29856905399157844138796057965862367,25962752021863252519119547878776289,271180036964486970131641859677476363746,271180036954583449817358817478283369955,1878273505521935811774504696244487292975950375317581010901029278510605787676593156357634498024,21905774902142890748511584419683817,32454083870705731396463146419363307,83493363180,10074067314483781539354205262143109874424161320774711314104865724278687816171722056685732815152992951146388973,43243523518530599723453031593025006,24285243672587235450047245574525251961628644129724647925422035387184629334549592284656,27684914240317292014174087851220024137809755898853533832609469016381683700068053687793,27684914240317292014174087851220024137809755887964498091139438185553696262251470921202,116933601584033243986783606734005638168190645181941,212690516010915964745403122748622675446,265863855375867962913309200400767262199,1547527821621671328104104065539780591699103980951019005,26045129580009821645659230850457086,16876707985128705475861627487657471]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3677596911342173165182424809606456500699651232440283389255241358489409087044522476122637125319667733583667564182411114067380059085816102001439275557670364780468395556995296288649125334364648680066835987918110303976667374520935537957556354877585836670711156368916971496447888195409317614475445881775414000209328423000243411825221673911778250426931959909932345303038425289446587352394737517444080853369015196839359558156059671529275722163543791656275810999937480128740862669125007709114103667584661556902693954184885047938346907977485470010470531804706657741544707566498022162782156818651568604857603277611670484167787921735505813082772381424891079644847994864598449395702475542308244751100232019871815026964084329214498005338346596466914070695275327175294486213258756849186146659827903468144301451174390774256463093188381766962959163219992218546225098955308222913696304640593168834594557367133709503523694015275218632069910288036156463257197099794239831642365219563472306352986231676974016488037744448096159483822840700594959137088676590309825738579081614918835100137898963765545747954647890558438691985232871440053410562920103260523772034610108868925062177604361269900393034246993441268058230098091553549724043003677450225314499957120953821789954620663653739921108693637571570855827248064900320588508328390393335961625418213007600695214560266313446451972355280159814489013092158723507527966719175856836174190277692838966520116077142761152355539215744371268906596844410869653147062693900032198053040734978382640519976047743830038922667572309401766370208434617756973811704057323416880301011638420856067613732101419034104738188385223305352772278829256847246122938302332487666128027390730076003697553551102996227204022179110834594392192578783719969957621125252603836751399684841412584525159475812772418378318257590245394406640336256129068412827811443279917561172938703859373148525763645974350798479662300183041562355190933417091310329665274596776451159327783960053126924973890400075805436739328660737579746206981966676789443838117080089068301117198214020270189074773336412481857206486972063150737527610475627927291787542607499748546047088652150614575639617600308794175314222217861375868884951136821198186146111763014853553043748688652990503262395272218222412619135940395330927297941895797010039276772541103974432941902950801389275480750681155516153436162263684559799826594699711952260214109849254961537122552591776290166302153537155063353180689529544786081986699028141944450726486967787808393739774928679848973060343094946162605436166621651127132208175270824336133221349617099651330962238623919790928408615027436970028875458516330619118277480084734540987591807522494452198444936195642915804380997459251215159347116952516194445756374705497270298179832772668300056770765243988939165308250133030427125657078803335626074323928506372982737296151770047894025800533044777582341753079805021952902219733774289070440661686993026583809549158344450712)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [138253991913213185178547718289151761920,11062487351322253089309488979098320861083540993,69180182182569207021749842774019615838789016462915742014741424591009983534663221865302584411869683202,4660951425692861481990445865741582276762785686343606552936913813907968572644002366014157915234691552850845187,38182514099434170919670045208845661973814884674289355903813809497764027923981198385416162524494678559346036678148,38182514099434170919670045209209912391107208875086755011343219292759479206303474545650877351320723112822013271557,38182550829008197893452775636976480224936217825244124400119791628489841600762353110417607426972342824310824607238,4842280038183766306209544450665150218498194197961741605485541656447962204225447608468328661935136593167507036343074135560,4660955911744164781913134681107718934386643642078448569809904859733749422252970103909730084391646303168339465,38182550829008197893452775636976480224935113518847299683517986594336847590297084702780140176329707801107874553354,38182550829008197893477220069056744475262659067905611328980014010056290107626994548407107578752912395058051915275,38182514097194426177492240998956012124949034764296275437049744587022366173941579474666312094961549414113719983628,38182514099434170919670045209149203988225154841609003294853735884631819208305193732076879062456947294865910242829,39665920512560792947368119374222099859112264848562210587897800181633930203952979076557438705011727606426734128654602941341198,38182514079275921260510550308241782045136499584377509373317158187462554272892084247288819711900528518817715953169,568963797081648126644099049868577506805723319509449356354835805976067303746066900435341259172171634286099,446097317110909466358947349,4660951425692861481990445865600779096250209192708544235166349317958392271290583440142177493081069187208683031,1101591521132577415211475852704309672439437500435602971,29938936276056856999527197572898334,44866740315001141342709766756212256,82525878671825625724389818107955659782575596785653854198813897804878930011563824954798572154172257053331772153382,30506011848043777960028201499139625,3564753573092281021417688125511431783939265201687962239182879626063954556403064370,2308629782568823608051042648757317378776627,2308629783948037376709519607059730924838452,18323709089112918750924913933323139960218016921680888689342919084749460262180086227324918738198073,281815158995071367797147947480680504893,568963797081648126644099020222183717552344965372208205024834712688907585450307019803227173244612838006335,2285669758220615501456649692864187653047582422108245728957981923838278629924895883464237391427,303082807224773112025065313769204489796,3733735970368301969457898135110,4068674410422835963088763833033654843203987053281495087087835746469224178840247880,38944762012251705233330202360159820,20446788490147275818915402715274833,1383044464417121757460145315876831728475731,23853926181988661291393373482098264,38944454997077333360948881503821401,17039152406717384271822769696213535017138069087,31074691792740350234696184156954216,21806570414999572904296042122498638252584772113054300926844883659314248384636128025651228773656533279889523182650361430655207038706097783,568963797081648126644099020223993410658444225521783897489970646978743885831681872521083228396286803811962,18824324433768419273541641257098875,69453588510943374530735226225233406246836834610809598327280267792440445749760831430839236224377527933,281815159173334733749390673818695245439,1121690325927729067881285032815872747019905,303081509101040876746742897576557944450,16714508108865358656111707921325700,2047306219486845120473586071449422635114117,3723878398533656491556548157062,37970849813664483375029323817426568,45191149905757299415808976963673737,2269469455433693579402461308187741501417488674122646390018439811438112703587867206989374561932,4061289953507486657191409432132267813821231966973863062861548784218724453093482126,4842031312719038115464466286030206188537480873247341260847488564806237544582173005267446040641130456534168363176195890854,23853213104343384557478536091377319,33270079911960439571293765328355088527301861895994476080017328248846604527651836403368,2236876381153520522498286729639232776377082127807266408762822483754518483102142902638283595434,3379506132851231935323985333400881852759974518286743129885400037920382790541778606,2482855021561657932582475191281853432864433,9188849019100974171748564404140809738458275513,1372102919464150566638032043971118906252987,2236791835778194181945342238446095547424171341371623215410357467276547709242302952145885077180,4398207115073157426914880504927120752115777953777800623362877725596944037050448709673989134265331272716676286725492940477,30506001937269171051664865461280447,167499441442216961070835467190312410818,43893184640729153282486028650094275,233260019530008292773460783746499239270865578467778886819070605453158122992659352465448651,4165497488814418156772680031555258096507996671569518384648735543164310468785225887743437885214141613650222798,239227898366923922233998683885083269233240817571211383344584306179797342289732052232445652,1547595781492403268279988790270198337435201751162068693,10073959806735923344495936382755439685443426112619668837506842004437170359511980978647960702471800402649816790,244591987909753951450911032740913127127,1372155427945475073749584751519938380340956,47371563053654512606941,1959754942996815240951102292265223573959754499588454103861534913669084646900967753150280507105,4660466868015415366156056806063077959650632127140941148276882588991284741910820901188954661950813562247937276760373173992,434248386370445142331131889598146966543348817597266689577674640458654237859562,253903155380969618437447795774301118191,316485544797267464763644828065525683002372994217457443338595536623832215778299367394174395200236340336467410271608561,1408687486448241403206522140207745609946303118230613210472656376104921601110272130138466902311205925276681173965023950999917632265976,171958921685576343164840311704673807291077257993529310494407420966559757412383633718865393861402003724826557377290341635535773438,10005052861550576072360632763586792032583479489544934530816,213357807742454971205278007102643150595,4620119213670197327029079248486354115234249885446531732729397135986916076066721810288671371665200584644213224024995634951,8478123475054299802275975505422700307673612698094545362032701876246395646969713951205024886693640,4842031312568456170333022351173799235267056515011182218633551220812840455295713961970061416746651373131080670990387224330,2086163570341792501157745541061189783374734626577896725855671319648972288646269754842736238349,4115773530448207983312179271919818624659680382347279502283498348845804676130934410813984515356812779214421980245136252688,30506011848043778176200983613021969,69453588510943374530898265106928354280789146785817176993369501622319317581864905189970882774817677077,2221506860865688626709053762538601487834902,1731606914072378329279734819188472846614223689833010869624160333743874091722604998011062066973,2281606628289840310302241308639494927775721907764621671504136092442498966336517803620697382686,3379506132851231935325592271445140843035516480379084292487922240914165583377080095,37684305967486490786999830060858140350306197261582591674736748611731450818391896520213748302404955614246302128697906836545314,64636277555773243625789984816655894874625093167100959406393784699584172969445365459951812207365742950241243766564,370016759043359884671409788800384357777031862359674684769269468211605362974502,529500235393468653630542833182446183482514394689145379565130787648507601768271871799909195135934533776565740481290026,1229744545225070989685891792276348455086402351781032602487000021893908627115772763078322567958079443574572,271179956003210821818590253090073222957,140912285378089370295122160470866698031,33103031854804450847416890883317552,1077386674075433177469189336015209268149610059136648692617665627572872258539043151880113726290493015596851,2236791835899788850692334374310256301957521553523304038542215379630327422854627494614936067897,1747827161026359502094195381435814470262590,10202709293222733751811381981647014953066217664361164969746204691488352047307497994806757937392405795187203903,18418567331989838239479334831398722,63885019202873956659998443374402277510639174611584611058898996154726396256430008260316385431345260463430733766476,63734712477576431333413515123752353840268173258632643575353277358132624659278381183043529373044337881403145428816,1121686338243731792687061695599641170059117,312791155337428343411219156209205648842140943236279113138942180137975680910240009198782233687863518798188770599477168,941986672533550431836393777442716497485747,40751334631021522863924621639522113108888701304488797347751179504014434289,2562385145426090077303120454137088212591286202566580025722191360839511516731212781088356913460559835383885727168771235839]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 93172913323325473464382897832352434341054235000625713609841353143999283910980510072999335877156797582175970926347923073675708823540183894037090473477115339540684805316512724522608166669783322477430521030902928696618181945075421607827106551419423584716836590829618143909741585531434254110173179518539855614731986044774602263244629857542518568680651241260923744120579429685378180937609929333676384116505927117301813680309538449452186701160752841144846223754218324209823768567867987142615980472913569989593402093999797959333487906448482670648215124754065366321966349902580989690284283699452328065033988809561226047986444425272158071588556520412204264374589127352400365178811637032626464223707791107832198569304237727242978867567024470835406828488280016347687269852665051554707393112928316250962239077348196281224433162577982418208872496167189990581796354469970303415069219669085843255922935895826615767841957835902620168093271155838846348922085871439822359219149120659118383733771871904388249162743309352859032324055334684740312656444868784246701829259842075885837013409078144033295352785358559267634184255337828676248162697918073149195819035207269423283107529956304250578521435422333300265381976019593081891266201986113476059825219222843920729123750867899283931430278508043585835689736374318428429472058969590972566503459364605633861220044711562487289733224823013485756279768586013330024829841121308136483609969456107207885762460880145154706223207583762413028217587763039164889379917759890843538366919064624802052671124968131679954731830120395705258681091909058488448029391509683914477721439139517529451367565593765623335235060340771039970168507591379124197621864883652166448423505629278922861880749253907829061169283935566247856626780824791788140183996835302598558744764949187828616537597535549523870185579301142242978426010721866971793443264537281205684286223720058267410509382228732910251077789642220502718402620208027688970444699748508487513118012916422237407013685946777174299490295078497295497641670637367294080151781001943542192299527393981558404600729649054857647517216875908840732675402110417738082308621790861749427375478703216416539416327059880903189417696286971217576317910194330284596246918668677689278774914669392379896471569826765487440956466656228229947396166894048486431139862751429436948638762651891001197161105607124601135309131394748943155920894648689395607940252050111334797999980572177484561525475385688940663530894522552100399912073693377226994767013438598395179451333903005841245768082507807488436691578718128240853764935981494194131942772188055118157692676500640206014141404667474612465604798425907572324937845485524216807782509053344475151016091320639654300923632879500205448521027858266734512480382761490229190451803237444864837668574194063398208740255828965293711883182346058872301236317446167031588496008695766665378979400912513488019785856406802789716511311229608329740281861332988144036536860346203633861869764479590563739894698328120523134752176447318188680465756099539861398037971298508343167185096070146502922975928031027198737095811691185078159866780131296255441817562734740018234537409861646535434510632688805261653637152446252041241199179493253346726833458391736857293400121994551564393992749220024322717654046800958242906832065874211411378818876919586688864232)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2562385144524212975781590866647763560374782303761843011753459011634178628575924442483519790969915728385807521923400310821,35038528733493932797909517980791899107311311877327806589649133834402054874081265893509969746849192769000506811292629318508657,18323798722177808041589283397262398316727697970862807071213098375700949376856276916688237823795319,25802790709378596996038248794023359938982327696585293096333633314347692467084433039549,4660951425692861404569649276904263592400217123410010346932913873851993555705714240917396385910036509445169451,8367251909734142051124757799573103273685199020032504207089193528988514104990300662359435925178167312210207021,24896577702984072137897762944534446883945584267420224558347880693313305620226848052741731002334897132072751147035757008464608605237256501,38182514079275920626242718999255295929862629073202463991338143077156244424109850227133764835246169877214975336836,3557362784238736384015014399259680975719555859420166257966767121751218173066355077,200727545010068633427437175711000469894,21806570414999572904296042122498638252584772129352578455440057581180563112964768054747430052881258236977721029556731342686479348643504519,44866631352098872689025820943098248,4115773534657401795439313803542213782668603092484511209546861329752700846310703895970778007725532408355567694669113205153,4842031312568291033947986260317183526805905686768891849729507692056004002129048863825508699640750239009701339979755659704,2661934865112212197982740916168274907763061980988061009806478725090796146292494702025222728305195614849491204407220702247428391281095,4842031312568291033947986260317183526805905686768891849729507692056004002129227269787096944625882524755882526871803503088,2308629782487594929596852078492262933471729,1463497535098446723777431077601078971499990560394931626135335482589542636789872681326774395684813983380989287952829856653936837185396541925466621,2253165209115650264388802058772598934208486157080478329745653721559381084152111444793140453887]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 419731659413808919799332284013108296869927834154430998496805157664373948778347293837647329102243271542324339452231324590069261547242921190056157887876287208565195219181171565861595586921039658533785500176057998236877267521825340706489274772104794456060876919535859686080795549149592422979228537424265582814822774970432445261495090873787868190797599006716165044910500865461788094583464608900236427807663427621399200471396650252197793777380121060790953977208507256719268164561169332058721511646258858466578980600133220487258811301252987361931002276866346388539918827014540054399009565783362876926170782038447670280974128339210467594029577574204738462627947772028727607541510648398241317796496550956186783351239177473808708270012250964580920290985785828497722940369663683347164480336021439908008621268586804518890543039410669299188224591328369913307997114220309902146188416336265884412540285835980417786035828361495247376828781377287810922773745561134456737440297081560770220483740048825479993316989759412862079564984179467661568541469814378670238498512598403799364734745104749783466575492150062979850034038493694884631782793852531737760132972709298482276704581814486989553330131274441427774710563022646161603558822273954047054635485076507393574193093106849202881191015289762862324012228158453934190237948711846161027764478929203477437098071113295858339061920322084943406985083385723494964375742692620353464333561337425578572765199893175767382945133493807633596556431980757248278315926224871411841511460080372521905345123046562034278976805923386453130946446471462024141962908769117130610605212796239702989793305661813697955658215860711163945986221546233066173301144760528075514992483842288366340833302798272421385000263188627206427988954512937755759079985461781095734327305238714149034312957084897276435508274409983678235857361468390219404534300656481318479864526523177527216617225469711840337475038269456012381719433146035527154562960705663148334803321121818784380642135558611855219663572503152012736230197073821373402123050251959277597963174552337940758842381170795864846945929683446752182121760026434252701127930625472974267228796513676813093086367126046723443566217447792834853455737790843259160500154458099033352124698696299479351182822793240388494465747785754538424740496328602479195969141979301338653983838624672246693814384671783560365512429966383265491388195138248219198469134269784942109034261422501149768937664315338822181714377743668172976503176032687911325622632366167649457897177437146454649573425620199333860921453133573602021679665651914473670059494403036053936255858040042620751365482693725012874857408398521695624401180847861210099203988411893386876470637223917082129408813400138322741900926514704064262509392388587362134835272528400991308377239409725103780665871089564926)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [324943220838893090574065055482942362754349862533523946804586700618080573686370079580802422290109695258467977168868301651419701910,4660951425692861404570644409073956233967125896062428839841628594159975959623921068753638747235159133256786661,63437848014499001583216307081176729307035112973878958256566749336016274207104571765902332009427247995,39665920512559440150104143189227170458368272645309188499907503908452903415814873780962656394330391117198210527667296160293804,8807603649198956252706227243975260954485521580095056948296045977094500364696288504786006108164861435565941738,676062974709393566023001402477642136704838147651336716778750355140210268899307996853396402094612564176390093806281727]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1231600559976374081180000032891047717434024595289477772263045214553161500716548518726851732168615628013313807825008329547654398627641792693180779907210912208120034736812485710380795564473291103749975687275864633925647280781509778978779820351162998273796935715980582683603651278899142215963279942242910756482880327685964971500842651916109297041552399449021715232692031502140363063096875918534291055589593165882997622817344074685411880788225655306307496585453602015812374987016336283353347158314838146749542388230313255921685314886093648138971602393393070764966119496359694201523919743114307225525719447072142623097335502315395082285419455286948097176866425908104637764621194123872875110372026483942921094571314958766369293907120619964282162197069559652211488336788163596557209252360210491258206629842166987958583267368381413972181842219224594523632175457787106178132577274815231085709594946001978952018780073083336038714077643107998644325276835506050272727284098799608609250479902443758140530497187302863052685388954681704189698234122981001925141257460164772632570674822566566681963534664498356944016792046719779975373929284927489590991946560454789936249538566250627043507380480403537380423191230121820389533887808375725258516330918272044242291970555212532503380202265729717809418930315016710160657878267739601337972243177770294545225519923192665804750071470683786402063418452248595738733961097810931641020263926479041220177921788428095144774008074929780616254989748261079974106401829765765682972691084575808943302717558545331450202375090046479070320337376512308906553062164941004059980084667883856619941793238358039299706275615893987907988285905639876473710513812090214303729802566183568039655649665846192531432767389619314857095872786629176783348812047186296479989277599985932770075068721900861585384692613350137477969333104967340469761289397826221062446638969580351318423511981415277136553003973031324369670815326243905771216435142468708060926838168964763135522445636381562011113698832678119000109331222500314247686739207275215353703981256907820049864294709203439888707667166895628117029060143172894580375317298819101140636112058201500736833871778818297722853126635245741412414370488576083477941857971064630959885468999709255582578762567377487097902017798014670245324009779900027906710275127050551845687086021674122074427957819798302657809299569650819752819594174098807261487806921079896554270194365627532113096454784439240829546071751407641183599188936957683457775747177286959839837351617245254374403587771156356603598081095142540658882363537227750323241534285151785970468812532037812614094619094697778110478114690311371529242570542297729970214002630883134546922279992433401370141829559105052239792118575496080933656526196370840832869194556642851713674260053631028560857)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [568963797081648120675006015247101826712021688857433143704833848716520516506841797134864221978799196185647,126333763076693001338767871574570841619591019494192224597092689772301892499230342092432455,211376036465684098029150702407189939128206425191854497828804765844848071534934622854718559,8807603649198956252708715074325367528776967815999482817195864909352761510870691607053227992465102355698918687,312791155337428343411219111387450490580648308856620278495681211442363210092599004430265743766499447290697446177482066,348932653486757012514218377358037034344,38182514079275920826564832933038427016926601455906690632520038161278588973580362770136470835831148054009042019741,25742741864565574096220565366011954626872048689306839763208325808225278890958545757618,8807603649198956252706226758278387886202923571938932097067532169088112656212962604903550065833763878505391559,1034939615519511272724887050897167398013959400709815320900995567966565553561736472308269458890,4842031312568291033948259666645555208609653746964916807218238679461531172107175750473068728236353912358637837334161237482,53990453275802985937611051879085621863061693474641825311844466593282025620316394657898493865250828659352657238404128155452649511111697191309588938963811482269230591]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 287843782863649356631360023019059547982789209461163345798254855789949689692076228618622206499618420975720326309352894421715117928710920468802244930693507551092594361118440794845704930534879797927633175857731606975640586259851508650003881943032894147419380010540317130022389521571172859722796857532822255938106466765267037067781200629280853494625096941358025942693989165538726578343436627128224992246779139362451280194842647207771674075313337300117161808247703625330853001912119758459870331036343703585065750406838475232075602790822040905808234146657303654034086351048487139722438095469842126912198125364561842399525524175418711651988316970547794176046447656952238807215244496688505479799051586064121388928154751515619502201232764898919493962287979004619405656453837914923445502274229836314252642571923709290222925840277297018021946571267324819797553085105908742421216703812524286771868489398847514142284493088308604118620789009051543638298615826984471973990596140292730188483116419478982348107031763476797408666030837544734563742318355794233428553690010159838818702574896110790419129492808037627067438483935491890553919951765494886477746309374403205469290238286139464212485737931197325168901194234931964432602341788261802647280788934160836088153685651324344980796089031510775858769225504515055462091320253485413819229296352583806558626704141311407041616138327557584891431242885752394437165657408021720202228549058815348674717504415977750211187974881284785229200985409264999703530622860844817280530454854080825016216868374626591526412588203453181401173212848205550656850236246515809233021919730994230190594427453550477895937336819843021935014922595996100893127800362614083288970869369594924948448896390385930813000071321903471911063243180526985534597388835873604136083741511438210464024431987691729995615191005084277986984580463578964119249435694167955738996265819381672441675322742619724449349695830560740186528024276841468438237328356428873331543006220557423607539166598407806332496185515805994640763957805116423793568751520092358147252936162532164861275448364168699526579726994129795701857060784713459335299053533109976061354503318850356739670586702120840181942151478668536491019914151953568084059673699499849927344883491029718607347274936683259158795085104086583781793059332686504656026686684228474736587687633987425129794365363446173781361946564844317475120045192638100279914481309215356696963346406407593616073509322233590443530857781286946547086451661673745766016367225720948849928736006646507025376642659116686524392940490099927763079450672980196146763876700029835577370659132915859739581341475106860481629248280771495293906103683043159730431653830565942958121576997289713673394769582085750289212229394199947908064435160414496495799188)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [39665920515025672935522233650105166258560459568897183245029761377460468344965022221694674533845099414651925426843268015040038,1165247794389572267480072564649413007812154,34059081598434926023695187963325316460060867808090481509527517689126364042352554944198,20716789229773984706330120559907594535640495787247264027552534250512746725767133270106257190964847373874062782626997101261498731067614925,324943220838886933709818299790272997700559238549572044059239296653263293990033243236727430618699201172963757631821721567487960790,69453588510943374105776406050855171970039702492010279818852621590738226503259658946550589742156719981,33103031852386599208192030580418432,28052094476915816170835901322106299994988641111242181646501239823190730626,149552754455369419012838401967275911087,8807603649198956252708715074325367528776967815999482817195864909352788748746491821559317482031819144728520680,312791155429172772461787446285267349146173463714556628064177198063357901964165333255361213823300954012296296263690233,151848240599789215056477110844964187612001867817750092656375244380899446814520840988544939261453840005161304689141790421826411133993879807999]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 8425908369598578005996468903230372993303465235504027706374876633597483608587020577333517019012002973041980851334533785962227145932402424294701734834031382681598470207974270239433263094628761566325478157516832355598339289532918702939627843420649400072152111945443127276542350592877889158103496501180459718889720747305783241615085213858339079520579507354188458262219951769744766664235916727225534321017774347477985770733851042015992634078458696979793804230655043187881251601036525020093917656254586764436280115747912854042099325765911016434550331182092484510818587451601648772541657467125112441220901847140975352471492665463811538004760586799263435588051959589838133079703439598370633404212234601301475172679949287054512937781797949718679307373194284987606370974369197168252796911885135049150415621787413467706243336907763535247346491158867828734765618924565305619275126121458540550392001980858501839295164967192685888178650229732481202771247836778116323828673972452366027895966349413447030121479483091243525739985401060421386532441329829592079544685093144219941706806142230447208766508691573700000988141854947564861994752473834881349270925736159920524131778937054899115714895385477818941285031703684563213056771671222731535189169431467683919247299967143849247542330120013336184161786384400841551513830780091884063723298968026941049032748012210094844785339280960953656570887074567838085620448610791008635420000100040948537511126445902407591595284042331489642974985310267839225206247369423711769096140516042072724804217813095384051050651487603915197635239513004742665645415279415258336464414786164066100091061198696223596294745614436327672464194066334075754231327861848315760982696493197049880372126589313897329303795879369560220151077661969208456379664460135116219019066349267588337798100414312264510751768450233935544293039192552497645473967328634131926256046777760760277062694959926708989702090422957197493815189138911701015521500230215072091715933016293941587713878056826175315814782012683826624553600554215960621563507833669511047532179064473355504185893007229601805180371142995558809186986143066416936960914697622997858531880400490248667996352658774914380593427196055384377744326836864176568687020840998544293575102852584564242873991358049413246737287538980471265386563059748848696047052150340150199505658295270152853069308857090500060572574931852490494944522516604390423951442257902342321530722346517828340933337122513074996680932373849664418714343718079764909464988210827485835636042000846492474986193604910363145044563274775562244333085722073756374491823828286869253728452249625550742632998853499814937939401124916110015463934028474892687045210110196429573403340837118336102058499407959520368571048471678649752895300185292163678499806895712603400004690891692617893352)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [281815158995067740428888890052562921635,8478221253777267346896533941754781734623987120606723610699782909025662414948688836248851286436139,947461099413453892906527931056601310964015,1048327955071930063732138428199601348229867021247926246764528702150399291068253556230488995801240412891443,25962682755250377268992095346796853,115709618486,116927892587787329545843521772612853030165166893375,281815159004973679185611436624155257154,44541984052677983956524303715150147,2308609179291400986568655659588873288689989,111910235561027701563992178964405038239676164576713044358220892652725356566898115561662790,281815159173340778526134768148231235913,2814875559135797818339182035558522377546058,138253748573827632040485981406441777491,18824324472457735318339504377702740,34400759436557670040780546606639445,3169281252668854067275066943831,4753999269073694484289868015961,4753961791635416667837070059866,281815159173333524528423154010167716187,2236780894788587835386206996342362577182347180660263258942714553053773478730575802515835857244,2285666275804271223163493818673286249395616528458286107416750989462744877898570749518755146077,380175675588462988768275641928414807704264011692484958,6484237446729305681015056237830433829193854446941740073204551949494624,5513679366711882648407043694697727124942917247730279463884821980522849,2060145019191591904061881330018,2060145019929749903983484873059,273044542820872537726162442494680500935420229332878616649902683749664050824746679185713508,25962742186043669632255315518957926,167497494330895010509609956180260989288,271844407573464186166708255270979119466,30506011840787713996916020431530347,82218968219229460580328753888158462485672856660332,25151990502776707549752960349841775,136925250427841938644420574668698069361,3179183571141677913261430319476,26936109643867417779956117622106486,271180767438244250514482370692709624185,211376036465684098029258548777684698877636417470044678881156958173684549858845036775221628,11182440455692914820428643752112022637628249006294805260669,13045727514478734424337981042334009654762817746528887712130,66690969646166463485612834520920711512727528235211771938449803,282480259840127418054408643319870990735,30505942508893287263506155704068496,945297599054858112084445727230258405190759979578326509357998708999320233714730074064789711265,66690969631197032296141588486259545276733544048763995127130534,239226562730176614478702761204881573819925566573766059157477758029184953579235315081816493,37159741609703309695206124794849710,36541956938209240966662420811063165305217582475695,1069699889406013868998261844402,20445926777484277096221559761709491,147926448097578800135835463931699537219043361058106660265557041646965354383119529109798615495121578421,32844913543508937153227156736519227471364137230790878250230997628022330605079020972470,4753995642296361760984998619575,36672904358092898354925688955775416,10544838505996790873140854002720035670525072782712800291260,107070094093786744646081890695130835763606978691061906827192767,370205900027974678770231356408006355397,8386791446458905734865920932373270029564791327996053137862,134831242798593198850035110392935510854925107669454,364888988044835015278616128166884977103,26286993318060046824709805784017360,212690516010925636151960039780141017553,364892882297199150815139200470286248402,937149455149357108954476014675429696941673028188877377866964350591286317503807332215095044563,271177440786321753299694869087009909206,289791501119667565757524818067067644376,2964507284251034510627688662363045691240439144804492304565997405458913389380643290,311059148824475478297567515156626942427,30506011840787714267134203002628572,12947516120026046677077149256520357755266402762425876425181,61523703130824295932535970667352868294458531423416141121516538440937950372630845849323381101488777696,25962742118342347886217193354471906,25962742186043669524162322023098852,69453588510943372466649528235396268381743718609666202339321851140495505447044147893273683649919822309,51968715595691677190187243822545387056638701514529733037849569292036793440577083739701380011219219582998135273458912000740288121507571861657999979536073776559139327]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 10369681448623993059201362459911282359704445917347766913113726869375747832950192781728916201951089481709461067833140973767815073099042352187555745716530270217099522608239849578607123545583061647183338098252263281919023110089028781407495136980293914769636951638607357443920371809667581409432823032130560622078277416302969336331985501977121302609013751746212108992455413769342023326779853043566249705483438545775655139295634293508870766823943602758513517531392418389343893090522451757878031072719823190817250359412686964424621244131949430966018292866006898601753174202094462510612700516113792702312811382383328355596531527881317771819292852487076611108527231311415203337330275494860600263904361842880656581934669488950532842608116414065695581359335031222902136930943199327669759467504505820772907852269333198234258529045290135200996941124556570815022714854659767304110887426162503901313857870051017442322224214736255639949064073373847845307511690014001918250391958152116722234205602336939080264922980656239139290403074662354140483589348456541455292102079355252906463427733748305395213363424911718897911273203146260819174276019877451765303150893127250390285247417449157305179968870992804606188806687904470395202211600620788755498942224476943490354051782972937242390897761421477533757427017921382190307160117823048490641778273891401075344512096909224727975704761356880294836174248254477713032521354522528548267999777974226483223525217492801138387212570908053715349300497810624807344356777420283802963160078426155039783877281985113292037984825464668272781079038558020093243399122123756938160930211540136595270913674625791904777400850529474771878595682722243598659099650790509958733668992840693992980737095541452200751107440535473576316734269254502158193834149330656380452611626446798900843819763489126417570590348062951899661424307477409871613639019285994557197358271762241383965774266332888604092142758307311714318658739599193897344357242408313275366505425973149349291794963090027751739816610405627232966164727510805308618639336883533099951715924434142332536199946554245246282705431266545096887626975563691367134708539796416088349787036727007249833677115203695628820271659714293898888810727587226857922224302220969080510818136570222577210894912458103455840526966218220230455515065757059293903159107824439960470052640453859128036336739731308643271253713209667276614472869594658517559244119801328225162634990092590021697766488195316200516132121768646273113633173314933531578517920881569008281161775566111939107338022007262280408972306499192258539852837960094465452942172118830911722195093865456277417913802714534082851677356925243291720250451381025920996308757677634070028817898784121713022487703842976929974669569280953900740268322166780088683560010170720665839753431367248136205752214791945110289746764584601837322467447889882003522135305337609967864057179541243766939264719616332724441686945488323078394197363367788362074437808202780615820093780671974764781013399317021750723747734182483358129526843155757369343311281912729463838962280810549730420037635319162938812854484081435523237688607786241761774603265049314593539458469133)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [69453588510943372466649528236058863027184183687551175839686251318410767000039957634710878205128059419,4753999269073784576075235338796,303082239337118504847311062328131463733,281815158975264327168581900465689864760,271180767448148981820602349378037623353,2341300876746955265890076960502016124561983,7847281165733071509520771637470435010827756343397945125440,568963797081648129628402859547770196515307842560221577317064111618777237968011348601546439423213506243137,34400779244806634040559831465863754,281811183622982011441178835392545434188,25963197755239946611986586878257749,244591987919674398055284643813293206127,26936109645077081469346885291649649,121319354978374359577964099074269142554329829452413,8386791446459307148279494483589817672493698998503160785534,271180767448148981525418415401665833602,1034939616672985752486083870478508440658962259427581808442232251549938143255577734930956921493,33207904660844987034264,3307912409379988781548408613529,26936258217225494326579274665306779,282480259840117746647797676485285161632,44542281182464305166252634697542310,3268310416200443119517873318571,2177973983284185192088931761632634967272108,2177973983284185192088931905767614252427949,43242859928264339102089824987949742,289791501119667565757524826864502844079,2674044787859239593324167932592,35374374528327423139978554136734386,1256606170408164245802237070565704468155371475909121358989484207734370576713172001001828558038733362309814,354246563187936337726579473214343555771,3644641772357612848886253529794,993848156205877428237341806108847068824440280237320901,29856974740725743986936139547650758,3644632099622890358545768164039,187093619676818545839800549486688065811837476678416,8478221253777267139393489979677336967183340475722111680656191704975790730922664409121921190439760,1227449572301947650757884281224135189678737052666367850227507061088561581069941664279511920417267173665617,65538393181146735252481526577973998443983091701007979735881846081914807577520275653511960985544564410060804041554,82375975667239573030885861427079467616592134342371534834862340091879204780017066345898001324545933247009898376019,348932166708926524136348511668171516757,18290423921259734702117330649834272346653617916237397141505756233778208344792450644073572654656342,295158683109080881313031383585200622900399728464475012894174030015137619197479631569801307783821044025378043457646167004345903961,279024077708196800362380248806092432033901173481622611088212686179225750476523715870075742,30506011840789042432707510090345311,21696115886713367581569410883856090192613504910596813965339494,158194359307965938592297879484937710440,568963797081648124157179296158839132301705733998561024659238088623101833040154072397765349364179696462697,877076629774086410166747934271788569830662515753605264844727102314,454392566466253114336284372495625826512635014200598751553412307025278408354752940203284535522178793064711249207602030,1383005125801671045934714585829428514612259402977553265,2308629783948027461099356543830505127422835,1104537542210353857928270353755960419593585397139549045,29858014610359924388068560595233654,281811183622982011441178769421579332471,8478221258750621305656813539893212853066404964887576731723397288574286786762741524046577494240120,8478221253777267495110408165519511876794847931727245662885363281045584385454396366377657225554809,34400779243598298606864944455756666,13660917426883264351073264033667283621488342445622248462334659800768938589001308449659,5405839580043280089228375634349648602248368670040117173960407539526524,60127351070435823495403787451923823378124902450608875803380860905810810145391060111545905973854258010366192757629,7339764534965310485278782647939919845962512491367295834335179552033118409568931730128396528957509969790479230,60127351070435823495399714374860527537820616187977289580714510482705115207307339154319686065117904424338838367103,4991221952191477257371895494938872712343738295689230655747563282305858554075271194666604207005784524141472640,40888090232352581692390567894539245259519904118286177531884038408649682505192659023523820741577593162849434315649,826535263452120697068102112999669455371322354404762793916983913778089685781242114957145735633966102326146,3169272790188116745079097404291,334955235183432349224063532192065497165987054537000366341194042643658564234902020537435040937058892528516159185726340,492563259969010266074347839030365658478836082563081566886709621882773647475553677897233767292894617276842107715300229,334955235183432349224063532192065497165987054537000366341194042643658564234902020537435040931012935192812112186551175,334955235183432349224063532192065497165987054537000366341194042643658564234902020537435040937058892528520558305979272,492563259969010266073279833288199506072401690022357062645655290749752718292486696924567193095476044251043453588319113,7339764534965310485278782647939919845962512502885827735583621847117902687470385265007547588392569013230742410,60127351070435823495403788446813196509993153079360691158808483153004228353237428407583228612227595771337043454859,60127351070435823495399714374860527537820616187985517907043701422259051449918713477189502585493702677788025269132,492563259969010266074314566085723100356234842021862801511354142781279410661099835735454192278541062478905245912116109,492563259969010266074347965327591080590100776107853006261164489058882532289534305457671676581600307349336571160669070,60127351070435823495399727305386120648954448488996923008182106151164533291608547571058010906595930263517134957455,60127351070435823495273417149438379213324699856718092698487839196026152775248648538589852720551716093478328970128,33184131783868959159153752777829265,29202461270773512509607270654377839762222435990029664394933794497804875494236129340306,60127351070435823495273417149438416268603721845662607273292456605061208721680080779005975782671888764410437675923,60127351070435823495403804361156761623165702051592631857075366367601053868364386502430489193331500172405060512660,492563259969010266074314566085723100356230318672345846096835889183099985598768875298864062145809387680701988177292181,895967350459632627597507647453602944654906681233027944764365075622491745943731219239766265783675955293078,29856964820279729855037263085742999,4575714142751846661379519196056,334955235183432349224063532192065497165987054537000366341194042643658564234902020537435040937058892528516158917290905,25962742176372263093370275501616026,334955235183432349224063532192065497165987054537000366341194042643658564234902020537435040931013968282542233079622555,25962742176372263093368073793350556,5659071313056726954894351014858778647349463486348266457579627006091836939830649361444785016040312816139976885368080411550,2003795266946496588842850656000175609654175,993848158881901505218739533760214541955515054213409696,33103031852387927499872723498970017,3479275619725248328994404160306048305324993442,4035078225666223844109835560475036096032258791893344881330640740729715024320670006881587242057076969098659848509999655844,291109219538546921698078647991052547854279331368162474259451750373683762496848459795910719971066491672870249486591046859742096293,371662855671451453318552525198740392023832190683253839223531246821358459153120335141699527133168155061964929135165725730685430694,62070749533385300304256827839319360840075854978479069672126146754334522561687544780246196225943284650,66690577303360200516638482261790904947753847081882024176364459,561513463624387840730931864571055148444353343944824187736134346297296180498280954533325167878247505732667428822068140,160040076275618918963952424505170094282381693891274775973862933846848949807566598173528838023947488737019743645822545308554807456921343339437,94535325958626834958353378972927865886621320806795357429348091580258864052577312865394521227168755657327013140875986936823755309525896375214,69453588510943374591651132151249517166064982632295478982560371016809959009672714825366339274645023663,5516497791230301218431796685744,669741501215052879916647627000404743662513,273044542806029439286932647996502004790294848307063861703979248802265339275264096730360754,194385115160649109284937266895939258811567102307251,492563259969010266074347839030365658478836082563081565241205064561567605320584495339883262310158751643262244366691254,303082807254484882779267769953964796855,150107657984025849329310319356609461218844877884079302775811190354576454403531934318022525810600324024,37159741609703309695206128017845178,239227716189825037039152764876286863014947612391128823809529803931584159243315006198262718,364888339037447930774478480711613066175,1666420270434880707002083270735591526627039392751117149472771978024392324180886929475152128962,199440278769632515899852766889242876335180013194967916170732290933030083096330781544688580,1408686131035609394899649333935182330267032561654032748371345328246854891460588306269505865362404858961084797605595203833973329472454,61480111598113551434668128275674481505893295598780068048908260505413362543857074574980996596923884783312587303879,576292523136348534400841447566994947109042673351513922206892813503992676549113046169085958025497803193809212541086664,4610032300083920340346633851232555073403020508011394405495462651611841255470617564491606292280222293850408381480848960457,719027515827586094963894873611914186995011671313856616592180652122286110080106203205396744293094193736688,719027515827586094963894873611914186995011668702484205976874513062716276768076051008913086232936774216689,26043812393670739803283620581780468,8807753712917702190680516132833625766845804570074901999358318017758846563781810298088185674171977425311869949,153399414255160610462071615287487510166998191858747478852954080982190088267040813338633826063627070463]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2095222648351519001178989037837120949599846413928890205305534556668811938453355670313754994973736923671608347888753232274617125305133387514938648266635901374865920458899532985474610945489374487358390034363608094442066917801357392815040903316956395416817262701904126766474565016299468927856035172992824260882124489485907231652031140692940332345899238462621275343440970494668427296367613824892000728355052419348730274677671231859993536956011232676266819689104451936271862278999541285485359764958642092883954913262457438260069171302337996999239783452920367513909304475391165838279359713702853953257143350263701641683604030612335430727070497065424970823693241857567976514945117590322497235015710119483597031218610383422681779165541722464905002249211304619352560075628302555740660853928937533748020277804878657402465943695141566285703520909991647297407839104853415528656806170562233534477622912840128509942752327642666151405636813049785753024996326426041719637209940933217993808607902428767871383211002172980006968145198338844838381918090852716993523924941806404376222684387520299808389291916654018096225432552292369344681342138155371993753451094799142219132753219714492684579096634744722641496134362839450588769750038113230767700939329299569216724485835718240403117802007611189595450139892358789969082311990225547445657332410285876408284200851572303807540515955611097917844970054295666735344010565379523251530610904417817551098798821165915070640273668175986957783312575022789214768715528614646337407337007042749163517525573657133295463400177731540097133883046554190435739497827578710839580037763600931586665263237868926571814176446536186763670872294197034664886422170210057421756058158621109096948410795755996547568572712031799635966318781430765596936851174143705138157739685081590087886212863185807134457867549621561289700365227474473469612666948632577768619635316777324488606054310863094476256977636926005139236948395180773952132736639342072012528571925595585636142887075676041443385035903547700746442235713672653667946204572153040353320575173426510602904475226973157076308356660968644652853646796758129263844802222732757432511581794353129756401038417735496798019127780525777050604450213111327729646032514452449372556216254375910481250078299457707582130910021628889783997199514854822211063831704620225712478101932774515249785612195775167614312387714955686572425575859144907479125452197476135425181265596071465089409338326410669802595054489461118263489373802148416791916233486735213068228294904940125766614018080542659266042269487944604197301607485157692117231112922015488605328314261917223457270639248323826209481844825665313511922354397255000756050049269592589695317648441577763907126982234914069085001077564802886524984039905290495052893401221201859216695835768429161924434650367389202340485356050558316560951946761641403698278939516200889908710760925135397698997039406518313751471759815469379727184778001435762437612405044146348198989818625232590053495378379781156437396702739291318530650320202205319874314725929103115735357063826452761010797902017025134586447860354779819027419376112294015479505894008921289022429937742766977533672496374621216141661284505207222580311298261313934288505184089618960671488244745895114233764308675540279565177157137856518583705311781625072912875852103682503717236166719623566136126422816858829200414853366620863673803691373789899709978946969564609484207693901286608861689754856914731442364116440444887915624961997271594300428869328607550395541726628921202096756708)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [29856964820279730287382827313310892,1547539513634769975327450011969782728191293735460515058,2253230855782856356225566461389567646128465730992729655830072546286108652719101259957465787658,60127351070435823495403792425520534244967426583493275121729087279741150811850905923605135592324510711328742157616,38182514079275920859825554364788550102459773686985834285253055739165275742481485941556298641464999008545366191409,1307903432148279707619339903489861407881539225091118860722909952691379023742858878626283236658,8578357880238647214931387940217541638649441120089079458192479677621795856209937381819228084088115,2971898076196979448164361168050929423662185000508709347215252031241322179851463990,40888090232352581692504643899356899055349263985502413577656502120646812157833215184155318700085504429455147380028,303082807254484882779267789745174097213,680954102095521369808056999509177311984373585949994482122332842400617462540555533575707722841327254550868934445346110,37484250257422094832352882158153023,171958839053580244383893903281509730111732275307213622352084424011490646768361868334198460668174682658712259068980103607725698391,111910842570957727507223405352109619679443289837748746341380336710376729596282910387481944,171958756179495755553803364606754586974643557984709380872169232836358016576229527495922806736244880855521095854616440607749549404,38182514090475191950909939004950002732453764374594284394864421782455321895386427683192040771389257789298318617952,3032763288989582612308928919636215999606113,1719484501988178956434837645094795203886634311478278708330389392254761235958213986,568963797081648106749226761531527734795714296564773145593247172259527451587815959869815183327204611304804,200727545039799748618193128810036538725,1408686130622429219646105196960121149296596248615306817539912333001823691850059171131227096070890017423265017697231163148817659964778,4287251065323056766639644388608619332499321916658290597426869190462997126306898412822487683867861429087671708704795897198,29856905399157844589162622336019823,281811183622982011441178789212788632944,30506001937268728167677502061063537,60127351070435823495399714374860527533297266738429970056666702729501526836507353571152230910170335677289316068722,29202409380538013417771662067854686348640520163953612756523985869656207236490246761847,6770976878199772750402780328559870791140052046498777204301639285449407907283413388589429201819691597852421623,6969753471737896340062389660886452778041533699287414119449661527928319]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 15277523128686409564667330538506234681971169843650932905371276283452501004766028496114808428245901366380051465275044013423718617076945001571098804810368794960252062817690224542801067163052414703108468156884119141999106012775644996619751148137701092075532154389625065847028546231063893248610194950341250754490968005546248530062335812413582831575314447316369045122858765510258574266756125610704613343959146667997247934739709155124261291639611435918365837745626689246696271640682796560318452731030506019003622816467868514517078719317715718064980563802494536290076247894769571316290434649212194219194895640076299167986653337125331509814705985242786919226209459997566504051456689429976112237497970968696755725080352567188626765488618889239692828455165506641106673920479519675423064075633247959154185878051866973453365584220984503257382033504522918248322228708924186798690353145755249943064903826728522953600137491369457201491267772717696107089254269593553309781206215174562421283414881646963131629303813430921701088253609124245380539403644990225929017304860972240949022334682575760011971832283398293489458684330760298138466003743167992100279731525809393152364329677535193420378866059992327647599824179523891816890928477118715409927306344164678418910474135990335272763061721090150939473678945618884030925788978722171854135152047685655956058987089714757915082593585533323215055590222505945003205549403889460994749399321588104655413627943414978276182217765742936392950036268899241309514386470967534539571112734043190296471573087098120001125013861543709466857631055244742079489562832418877150700947610011995648360079962488648728204845565205949722932956798539529186230793346499147021785117817608037249769355591959782978471143376270280926996293432816009787924256771026050338071082766244431285525585967525745415846966739892908756836639645774960303407333193933016012241459762483169248361940991235931687370158004067736909945235615336154595543264005674107717579087321910324494772620763323626522549069827990408730089123769629289616527866028087253900950946300585259795756950953746185965321897353484112344366403119670596693612702499960893860166864808621589480299093842306592659544379367456231331708766780173365612838343073961798530888558958672694459003958634441682252268656695627767224050976678427926984638332341464334372999245483270436518504849201596118980510495465446657978730068895774560248154995068797338372962176158794580204885259541313870253832654331306873648497727992125114046711822110673322052539081365182342904285705046514975485346327622276480500855285418415263574316460145263685806946221666806056862085875057528331741653083898659963366381941568673228194543552285091645063549665327392492053745810096521886592583158395303212908003291146426707099197658731219158392769323217931007915590641541528484029178062213038617593629656667528316023920839057644302466494365863372779038556985886805)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [24130642357928786941123494534480147518530694701,29939322512140481817058110910049839,100895417901870202278821058715779962792489760552664557850643329341195544967016187758678693779242856264,334955235183432349224063532192065497069644417457467317705778963374858518875276832332934365846733320052002650071347018,8478221253777267257975446854973765028229873047703252173950672733014006140786066043825809596198731,8807603649198956252716673156993345245802418450339260178803629804264729687585779724526778095978338178264313681,826535263452120697068102112999669455196076118447428057912470153963073904369895651368786285347161484930918,826535263452120697068102112999669455196076118447428057912470153963073904369796610119981339183895946571729,55467842586212538371169210127905845997562880100637473836048816622268627732125030611663179091503950133858360471551]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 18368337529959600296538534115080887451857977393619806044957915827213731746986164963705368281667436230473349252357652266573796273029950118472177871578572210023545402864716904889127194296035889154475537656231435303332337175766363981865931918837666918762507300356702601828939476125819226983076244378040871382039815272469037135576901540460922630031802658473991266856252418682698974322374404383963209924221540164079970637937507507554986509598985442384041546409400260929321876840221008075318295742501382254924914230335318644950351146419535014288284398556433886860591686975780407749833415411598424935671730036573136522175508024148566311875711651439902939872833976147477653463955430329898753998271246337042165707661706905539718774563260496928519477170577186267275836129535181891456206636325838918336019814594062250898048104411619341653387345669654527901579688500125600124804288288100039035415048686174302872084012831960532772471180680563304801282734509609317018285170913761185481068560775648853483289536897555101592164306064186862150345957581088685121129237181943579786060663880281745157666641816763172037693738374184960566860771939293733862490341575796480400356754883137139439181617809929415660453000262062809355710100348277072713508099927639258575659542542142615938814733544489834914864671910283985450785470890224537491689905824745210058400917578887344430598488677362720027237833516704099520286246342558667492031908275079292381954436099713010595582866351824002805681851087141871450353158046543669594438735356921924411787233620349013333649062291816670878374456357747952217444534089525617995982310398289086976575970431379065344040570910055853951506955416852126299924182612776421366001332408053645709269855978577855925595437513262892602876870409012647876490164329628296985121986606118155251592592722814082987511527916764357896532285448620401990306854296191438990018310808390122407571003190267650813386658706356747069926858985710677087615791956167162091928238131169288910429764282833622264042027464817712729434283545144057885110843634577913767024373560853135148870423937341093573340772994701670693740697462193495814586469922020626857954349605324731073639143262517272604808770485337071739514287749150321738894137182522852730237383454934565595942834791011679457732913598567476855695388527285694649507884742421582382518509333826432417246436629908585258293376545591604365420848611180588278685955653760111977514630095599494859658059155449105405599182260569883227953806893665468202348268178086884158016900967046586463711577630974663167735433673070930930824378075356187928472821630433693381283670409154107680294557536856938557729606911216009169545765807475349712952272510870771971969435750658087259711800759353098998261818948560833626719349884590853057194066726677940093345707843524546939140)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [100895417901870202278821058715779962792489760552664557850643329341195544967016187758678678385543196680,454392566466253114336284372495625826416292377121065702917997227795389382587420266775168079932368431132750156409188372,45397291991278341489942446702470319433278130244595036819288705929734773351102949541209813474153152066747384311871,12316335193099389926613898769016108739317597723713935284502359538720159297731468232260580857196790,33055360824657705730947772637804906316202188156402969593325870756496150138627993450104304106332450613250930360827959943737591,5120268714971372010766963159288,211376461491229466591464408205706495399872357310079815425098287368129408903785796913606913,492563259969010266074314460158857441589826487812098690682830509121161704981868303177244975356525961285597345234399516,60127351070435823495403801377217343164445849119307370498936931795074923930190868612171541513702685996521550360874,1034939117892732805101744382284828561379462001359157776447768214475981602857737344499084013915,32534718329481388133791710879953246,4660951425692861327158303347365145542779115417737651196571180125013222793980294782191492417318302982512685435,60127351070435823495273417149438379213325031086614616984919165535419575655819730521676411533649420678984663937404,69453588510943372405911469913516757915139258752435436221443065959636038583420372783714283841889874331,199440400275351226126182589481007917459265131089850166122069425477646498455623383732990384,33055360824656954160533471058481832409462546318105088906242932233057813392713552965140270152653869878228045203426278952251855,69453588510943372405911469913516569188929967842379534374398834671400252525201682902182187135639073232,20991059103942352367332270255363975890554162890145060711228919044360691009366990460903970498426213474205548657686005135028735]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 12957886978982439962897863342518930367792412845581817761506633121317151103466378066999468147346444249230087853282755551362442157208468758497929707241163153030648332616300720649513012571058429279347021806721837920249385329029237353919292566168093247614004353157178994637914741167939638288761301274971741694355714872615183717498119008947402796896009900805705219413243570514381629301481962881200777254947247839946550598553451657104954333730304752178896909044784753716571312501130756685120359351288574374645327041573555941414621763286409667208771969673769792500719969944415461488956895963212994818868019374687934045947830610290566416802224707227225774649491608387480353102225175461798550872329283510263044680746044434159579164866436859866446673428220646031421765419466331657776885626226054634409262372359790105660188503793173187750476048394864974290197213014141559248714932011522684683120972577026939350922098859410601972356442296777551280338851710874824592973162406943272990507328267137457562257471903808033287688393933095631438873714567132519953017150304312438745769941181847370731941030704717982182837974483594054914541439721848606163523931483722306285803012800955575358032212975581769452518295171737599762606890363598447753571020631159059788177152488077148806817871659571317411846650390469109067859436182607183875524437540974774535307108307237656112399427904645117770580942488887741122310558119571774150927621740063522165795839473668247070924110179847404183089346696843025946575347508187427585783613003890173401517424037954651304450319563791471226288849328025437439939413808208417169170021697522100457920891104813461601669023156558320060720386580139268522614373841896777114031656038053007282866708863434215576627612236659320532941114666905213517700331522339520347267295467405156508012198217186448229099433223136584828655270328949675171212472133472575955616754969979469332712533076376381562381427690049401965579316110504420819203934024936225492920008424515262252417528030177254282483336952671825009257899562839440408990578818015847281069660253869939315092567038137992992404020114254761395127233600116635533744485668237102596597163704847029994705270902302941521456116949292112608796617724750516582908476237069723131252727127546766630817462942974889607906240523690307066514940681957302408206105315008410675427100664817110084637184170649327685104238878038588003867383891104833404499727371895470934445111138152212985631619540895739623765066241077582996283274210012107291258803850626444990518141670753711184387879128672365985703841420372326369091149643599329334462699890544016975007935018984002912593404210075227858551178600243340517929565871589918133211972372053976261338207252913820974556161268603391553817711491097859737758262589762079967876213019528193493860488174156764834082075224309111516909126592068540351103319127334655626653)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [8478221253777267139393489979677338612687897796928153835625374262326295728166377982047255387025989,678712110468385619171310922482152132840047515629941188609071096426695019334327555307424784845023635157576,312791155392479034898135253732243104862065420116094215721835523211897507050615550256650813854120420342290853671318089,492563259969010266074314464233924283631930528599578387624464319492683895984164034157833744490419536846389390136685130,4660951425692861290489665630466275203556959900573177843292142990420581654464345711584996776094727495275885131,4660951425692861290489665630466275203556959900573177843292142990420581653134793197246422476464137278974964300,8578357880239132882154444372485271504126146999815740059902242712502108809312372107890529386213965,69453588584285622650877123179960956719016075228886647819859460199947373033334226497892496589554037326,1034939117892732846714968352434452986154511944655174982625342436953003452871575245242153153106,8478221257755974832849905457243268932341645588377788470371561931424857642556573829926123544359507,1034939118864082119643009447366394817132242432310829301331479930773008147661354651096279265876,568963797081648106749226761531527734809199206612936748448747923635324908261944109518468422267863038014037,568963797081648106749226761531527734809199206612936748448747923635324908992160376479015445462984031318614,10055266896298089159941573215855098448141672679768459952702307136881767737938150220759810319494616112892588631,568963797081648106749226761531527734809199206612936748448747923635324908748801171796138249502214594867801,3349261682015373974552816495483779600318428551520284429142052788553127434149487086343408814967365627930810815762529366618,38182514079275919691691340844779726466633658511021028218543067408283953405567573565939710654008147528209240535643,1191613656427102783388965204732325872529904334496675932101168511349885026728855689704374737983903245644380,38182514079275919691691340844779726466633658511021028218543067408283953405567573565939710654008147528209240535645,4660951425692861290489665630466275203556959900573177843292142990420581652470179268682234255466251167167787614,1034939117892732817766946043105404130261765692483198019307846270542862443007179243263870743135,8478221253777267139393489979677315574820552715134220504660117212824882978578228222414713981612640,11539956782058939814252121456656233628737954200048261404949718210480818365792927727788673476377204443093504608301874041472056776376562273,568963797081648106749226761531527734809199206612936748448747923635324908829841674900400911096186881028706,568963797081648106749226761531527734809199206612936748448747923635324908829930809001819111583374425305699,8478221253777267139393489979677315574820552715134220504660117212824863173956189309437710402957924,4660951425692861477916374216444174939089925371876857011281877539415290746928399339681221158537239576409387621,824295518709942892857544670719101010917954472950193408377570387989341490961038016757181821907678097683046,69453588510943372405911469913516569188929967842379534374175680207461847028518005069775685931744997991,568963797081648106749226761531527734809199206612936748448747923635324908424252907576768673592460995310184,69453588510943372405911469913516569188929967842379534374175680207461765988014900807114091959458837098,69453588510943372405911469913516569188929967842379534374175680207461847107748586173693130920096281195,69453588510943372405911469913516569188929967842379534374175680207462009376926517111686457302492230252,8478221253777267139393489979677315574820552715134220504660117212824882988250372793209883837182574,69453588510943372405911469913516569188929967842379534374175680207461522509964346643048902775724421743,8478221253777267139393489979677315574820552715134220504660117212824783937329128038269878496506480,69453588510943372405911469913516569188929967842379534374175680207461522589192509157313240369268372081,1034939118378414896586577179636529340426362705650227591568445050460055045226628579794977141362,69453588510943372405911469913516569188929967842379534374175680207460792323405528744567786022413382259,69453588510943372405911469913516569188929967842379534374175680207461441360512845598021352334454534772,9633263150955381996872196987030296679080368668803345492846464644945968663892027360247929279286529704266412661,4660951425692861294565727726013368160937939295030358258186033788318638710418812658279507329841753121483764342,69453588510943372405911469913516569188929967842379534374175680207461765908783110777377032341932847735,5366550819054694341212821364782959486860634513653752396864381083637306991474363487864388722394191021223499514653832229496,69453588510943372405911469913516569188929967842379534374175680207461441360512844860115545195622281849,38182514079275919691691340844779726466633658511021028218469423801548531343395777401015932998338843035436778107514,69453588510943372405911469913516569188929967842379534374175680207461279101236015646752153617611993723,568963797081648106749226761531527734795714296564773145593247172259524128274407865729560249809942006051452,824295518709942892857544670719101010917954472950193408377570387989341490961127150858600022394865641960061,8478221253777267139393489979677315574820552715134220504714580336678182745292038173316053851026046,312791155337428334114335464200435519214662930522284263165701666922816887139059930340135124454951896882194033800229503,69453588510943372405911469913516569188929967842379534374175680207461847117661777894533090152686924416,69453588510943372405911469913516569188929967842379534374175680207461847107746167583949947134695027329,69453588510943372405911469913516569188929967842379534374398834669406004813983414604940439701864690334,33137992820757388646168547203268508182657953141164565779996075050181051435138822264900436024627564638205208844775969530163933,109644487562831274242234059322839898834776686090026006768126016451876978360828785733178115728431231949,2971898076196992939656829344507485695479334498652315184471450812823160975785210831,13384328711059844967811409622100884796618949984892261669475880342550139522207181825576272895521744,109644420801002249976311067624802614957794254333523425002914379536846786775362317071675434925799093242,26107755706345429828740635032886005098400636122216914813715006626768676633284986549247]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 885226900485456807516845347665000935439018269177478459220274298642014036146222402538877370166488232653099971073817786841155633910205745995963852508833671462321211229753956604947163061846670690020640772956610649514004858393522236859868949172807412793768305502928682365258964518403220447107975258221960685792702793747920476531872674436832529385231412573055238642814348476217662334275502802472899480143404634810819306609689325559110135944662846281801449395553385025936381219154976856888604533142044429501996957496501978428393573444825182591393652373120667237100837188082235229858229935990292471348055952647432561108063430936965535303407933636524768502400861506908559511019658931990152035987104952523583720176723999428910873264096103624095197868159462716950507016180362318614739294387280751330696189434978034273991485800692605543349929267836632236610622570321179688660254924007230048841918444913919611846313535701002172052051412975206691848724894466797191961452266230143246896770466982493488066000264423412760790900946058869024752910071057221386496451505272964246017072232626666981680335076322652246752569134967253584486614938473520893556780698003175610585638602450112318694942092605895609931730497125665470459050782368769794216866319973077718034959470282556502001516127838725256023481563152816310474648488300681522716621532588710689035014005879075126717051661787515207611066834983491991820779549839635698255567449981829640436773817560082629881473134567271522333590318409119664251573877869471001413492207796434696930493370043823403551413064346306189605756796275624243751997655179359834863391569282615387651652559089483887350187629167533530917946313152994077846907228390428730571655386049577753575529341327875192872169224200159669152092437983405483701807354543906972277660864245505490623529782402394939067983901779624495524392892194958378781819710093795340827359762797097579749022925914706318030477621761494719976666019901520414542785582286021931971039606450659025090471994913343807864213666464262223505308599121397116999784853382568654139926043462143671387127059331753114994237453299419192188470955670364337823815202179240005923196343119548432078023300887915347265912485083604907097123741541346797877399652113653405315273431964903638000164015674932570355582229898692154018645082190677268116407386252022176932935509318320129983352915102873081388736703019332455456002972771970411164465795166899522327321593207149994753251298672530737108028238906610758943411520041387216353892726684732307165792175072442190835082689790377747571373282266742677712732932537901585387293717680118976980236317704213274772493388964532856986778073772327879510041902096084964722899509987888006782614379086876284434771023081588524777442284613725194435084530118490921742826690737930763087613006325575297305104359995897729066131448532351535664043886377878546082501399590770904115070583869300842274535822877194183233951222672110800979230461095037208352287414229360397699293189864753531614431272770890221477306028859559890585163367452312440635191465425899711870071876585162590012)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [69453588510943372405911469913516569188929967842379534374175680207461279130952623137286857607901983903,45397291991278341489942446702470319433278130244595036819288705929734773351098297243224566268598078833821233558689,1633829188361797481422291213635361913649774168077668660824692424588080031704992751615626818757,976598161178033579177879170857646947147338292344431621438186057060531211213794359409616627584865033893063,312791155429172772461854195885113352843247775819638886283802266852981654903669552300550690666666992136929568308180174,26936159154215434277492537510376820,1112347978420169043337569117402561104420598259299188980661840469553358418965578554832677090723,69453588510943372588066333999504335337247955131217927937803243835645027527844836885736430199260689830,2562385144524212986980314644314897989359198106098754960777914736938322348690429113601877498765287385746987662142083282349,4660951425692861424936030211420477683554161404615669030325709054691899027828143037782453943539622746930656689,1121686338243731792687061929828603235874232,38182514079275920793120780252407618627942303215150932382880262030660556192433884101957629292830689587611186607589,136925494222832954653368795563912771050,568963797081648123161865030907563253622797862329890284070444903558141950377313943067752063975961030407665,63734712477576431333433881504686870052548640124014308620242130668153632747711066226798130605708314462179045783039]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 132339621136403486611807144554330050212982416780732055600178190406031385554841457571317310356924919942531057477817835863308023666768626791380233592330161240259125748476309151614294389817013641019055380208014637369132058008527563046949923175743201099382385262720928853473356069467302320850187829896042947489990238314630234118252195285223857734138151454676268335995367946396587765039318948216967402518387542722049129874672641790563739066598914439410214729029531168606506428233698101043661673397063747811900979566630361703682349332980010542082125974084026807288591407176659096697328634018362504665532789623604970725771359884227193707059307363374844084849630928372574713189678023603589359022412704985368936837158190064564240437158006436318895358834400730327325855751359461963696135966837408868645551064388783084868090236285659762457512801050543278621775656759675146747710023193145523693200770040422491613096094626995649961438966556166298161124215047931211583746010711007005248660867579808608987104497462178962840695397219634552095141203798527342890344287353214047793242009824542035695324266807067935424200435737527585941673698214068392088670829627026159835635160551033268548618637529748181635626713796684978202721924938431605187431639705691436728396531724712680791401777760702454095236507144397791191983978665388687586226694633290570055967350218851114246924531185341466777743080395839795450165316066776766018911643836047224988368067918656569210253875759926072220462344926440884034382106151461156533662783494474856487730936523244986345590946829611617202545043792464180500875027565717867994093543202898061409858907096062602068730949647649548041366303120961552145991930386465678354149197701106593301652085464476912663215592310602343930299082529718332485439721578273193249531947835877640865820644799015438939336199371261116104601874956680292212496716042824407846764578509630419632387155730414413941604559254163394338108772490592638110834749025702048484968508112545983530306034611940114399284539298826530473861059418643105152751455931897952016919912945965367087600713388725811273448896718725346049298964350345222963703733723481019782375944727937470074226440693632221781506869496799617058277865941924851039538550781016223917054131091858110315160729222666744950791393014477602341438599163154171115491009870190517679136480926340564740507491014681899537555532242196549803674481783807649042074508621790798811767661648220650485697271872517642215215910085687590469821066414934247967894062548050324020006705985738317500252140078271732681109668969723245953333538508685633526746803630117479775748903020770794996013943422213876020795151877374937210178064625284649196187935111692501560248809675418519869754635730704515809265646195962249128809334109469094197878204596177888539831241990404817511900663082066412263995363045609971865144181)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [8478221253777267383950002497695964270166702323386854123746178002192902184404329082172630781507119,38182514079275920859837778570485915339341682263483537355954329702125331838545254555439106833171766759257836467760,4660951425692861433084174116795477307429198555887113274212034586259102457083958875211615204179212748657374769,38182514079275919691691340844779822809270738044069663633548707569929177175730340413777764491152245955774268945970,38182514079275919691691340844779822809270738044069663633548707569929177175730340413777770537109581664220388374067,4660951425692861433085169006168609175679827307702468701834281779677310303452254912534253577516973719508071988,568963797081648124155782973241635413504526028796238374895265994965206085780344304337159005107772815685173,4660951425692861429011097053499637003142935932529216937052551034500406984737324518808226843623880170489886262,4660951425692861429024027579092748136975236943934318075457279939982248674571418387316547945851465899599574586,568963797081648106749226761531529170412879259050930494569967799914375706728252306243835438151030198613563,4660951425692861433101083349733722348228799539643166968717496376502825430410349759794834681421374787525129789,45367528243375334316064412721410297875763670346290228673702272986094866917544289893951714055214784665778310110160312680429118,38182514079275920826564833927927792733577791527762747482221630028463455053742656185733959747942170619138298459711,69453588510943374530735226225233406248482339168130804369435236974997471666841087415268475033108985408,38182514079275919691691340844779822809270738044069663633548707569929177175730340413777770537109581659820999685697,38182514079275920859837778570485915339341682330883404425663528947987379745466287582463541617977739570834401506882,38182514079275919691691340844779822809270738044069663633548707569929177175730340413777764492185335685895162017347,2562385145275783352007236166354324781954008188908629093430992775860576812426158844843584346686370871369759576792028526148,4660951425692861433098099410315263628375867254381808830282923850372887256892459500847155052607198904014976581,4660951425692861429011097053499632479793486376981366560053858276975793573377418481536551520256879671780685384,1408686130870345402702086945646467769221722275288713884398097877865794564012099069971229293626971714181125702592877424403146260723273,2297891170954205177217217214032,30411136949495959764701168805630197806345466871668922882891804916280593554703522316137925015931254135938488474726227507263057,38182514079275920859833704498533209311889902419422863405525470386339418321498129486344739741041319589885664933458,8478221253777267139393489979677315574820552715134220504660117212824863171537599656330315595626067,69453588510943372405911469913516569188929967842379534374175718327063283882262167732082777099809699412,523346077309943452958907492829670261189767135390049228368363015831943649544839063527287325588270537921874191475390051,63885019202873956660026973316201855726529984424386778435388816358652803104414972218997096075131441978900306048613,312791155429172772461854220338497494226136708168312833772752591676666380082015596178387562530992581541686532613715558,38182514079275919758457238968069288867527258609976568797387264858766872121716162306565926611150764202284590151273,453161253772615786860900652492496338484883635268863657709624113399608557985426872885098649180629622209454869414262414,8478221253777267339485840230566545230327683746198377431592818984954753891455281287684363164694237,2384782972571265371700228126572995366199746444516007732320801852865826235456933022359444790728265973147960401546047882343015658927838,29856964829951874227634466380625716,8478221253777267339485840230566545227515444080050697508090503890100078413943522345493140665907082,8478221253777267339486745298164200876986619955576876682692016235338561006218297348771220113438623,568963797482153849990993127130151908766598733888961074282047455050863664747398628387533347891859956021239,6590936566008762465511590760123530807440632123782320258284213815057102994689000896674317095535942488944772957763110361245704191059619680041567665148448334788607]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 74186335249194695488782307174278040787597040291210581630527874145082421960646977606394832232794626340980505917631866826748199223801916246910437669674247853850156570512735284684273442417783618957932922699400058089824158251399427428038898682243557489491608204439544346746283054461396412455070127089295858798777023012191590684437653689988246285570092808224313673271025952892701266026129007545837115043065560593575892621659179528430774896391858233163511652176280552478112436034447213918722124136860200955501095549565063809841848799639337722146099329356272862612295681361083739877089852407413122942296726493815658809516599053931509315134739616204862911962584252124072034515398174911326696931227139107667526089863315452347611959550983677128230115776744180988217164174549681895849386601098298538249596984410507542568849064144745352292756357572964023106179671524172639681443513965111466622510455013951065728586435195670023653571670339554389615087276282230654989181177028398835824768809146661061580594333699647856751982428235249098075798983177034191303384054763682068412784349964261005223122370081002875646558765941217544503844312625011297808102823907691082458474351666275334786130895829860142627799880477334909078682038708056590775835211153783977438576925904554931475592458604810376416309128826116486747948234737483397429745671588218399753614449110591020674338373392343136900427566022797150631332465799194493253521791534330548402456772325028714388553841699966639455738804124905319847898085507481534324165634715902109075118472790377930350481245790185050915173674414613867547127363191286199131519128637056911918698715789176591216777254809546017422353665251145413716340643150475635712509739275782108206192060256140495414160163759863996582616267206604165550106405051241964278014019618689892999307697387598102395502183127419178197144950619838043367508954634783984456738945224671565620731546494985139094320700206415559066246452941319724609698081197156829585676394746023949022130804179379570811810102322472215228329159342199868266561298570545527243531437537653745635182018109122314440234623593454528673647735659419883674627536667418281034878762768337724936001161048596727000817436370165496140363008993933298969252063178069892933825393732662062343582162640311799608738560005443983154611501372948055634135934518558763762482140377329254241694586990581507238458324899167407851581771149484468385751094684389116303794780383742764746350906191079911654566180130283667133577558575776429756788723932522329245534770771583864884959953729692590990376403735557880161318203767709436570247639989989212400958746321511618017496578726687085728138372914390650534278777237018155428096288068971676063321080311333652407200689130578621472720346125117808414865718146536867216773519027706480277215081956692524026386110533988578192151709795109285807381954052157448601456507230770358511505781670788104734110371958080698011412011204313926277564633510400551695557533559478193350238986178546769125791252873852)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [8478221253777267139393489979677338613893199418816843483585727264839808588648086081201998496119033,8478221253777267191271966006801815085344583268930175455904923518080156451901033566544875407653210,312791155392479034898135253732243104862062705907489700665095648395704371259167410504090599887757496757920626527811934,1034939117892732805101744382284829766681083890048805736800770727969025372530713497810409470313,370017532456847999909331738699283895033851115543377325356771073469767648295280,69453588510943372405911469913516569188929967842379534374666443611788372291681843224212220039936457075,34400779250851853524535127854823797,119213642721927927145737196236386378031567660487287356822046509180474351484069223266672725552963631478,69453588510943372405911469913516569188929967842379534374175707434703904337034360728225992345183697271,6160718086723498003479052056786198261110208713871253203431308626508158,171958756179495749089898488769773149918585333228830418064441058195841586080088134524057410305398768828712472443310529609977674111,949721224271899928649368611406173688100713733087891301890968480318970344952141754649030389370826453531009,1034939117892732844905716958101387432661215303894426422417998926552369639755050495118510504322,8478221253777267406182083631260673794304571111202612355076330152363718778182849676242325837298051,68544527687098608882681550776260427655780627401391093310730433959377447084767588218191389797443223374785690057092,68544527687098608882681550776260412834393205024918079093644352847325241866209551016199192746872470361905096145285,8478221253777267406182083631260673791492331445054932431574015057995890479980185211691951672375687,568963797081648106749226791176114260600378247028921839323373415188778485999847386264933018099818455742856,8478221256761328360017666971271683861684423226374441776494359421001355851699778370155603332020617,68544527687097241784192295894512243888990318593654543954067531372846131330238510898938941319560314727846958446986,69453588510943375441702164986807373950457520642315009108460330124456304334293408317481812609896397195,8478221256761571208497623587935170628519815565326712897494245577883690404821256922201937248631180,8478221256761449791691859479868238162150639095395047747066804819163612166545648240684111923100045,568963797081648131617209967514284926732843092268310294681704541132026404941005308245381090960086373874062,2562385146778979052109177515022519645436718701828105040962465490587094411033922471449417446727723319728666387070956190096,68544527687098608882681550776260242384817798888641036650262653532148566628762683657330688839179331344728739395986,68544527687098608882681550775531741550233150487047883939761155148199819033300688687366241921392875817640134818196,676028851320983259177613134608647749001081812508788781541496694473363881091654515990822880908442210654992019075742104,949721224271920300006328204237927366692114458091176834851727451159899383770363982260318544283278384413081,1034939117892732805101744382284828561379462001359157776447768539044052862855879338651069561244,568963797081648128136493851310598612894390825200238617781817995348783187051942085728986372574395980954013,949721224271920300006328196829043348650417131132935446452837805470986111561198453086700081650167468636575,4660951425692861433084174116795477307429104187845451917781813697770055278331506271174531809281082497114945952,5538028350021403114750401514148263208493388745235293348896923449374562986050760974695631367796744699864178229186259958178,949721224271920300006328196827233655355594949688580033430220335664232573995737768264372015959757654440356,5165090824449277222814684704608962746090168631188730049011621832273946417762168858533567706964134185020217151088767383974,8478221253777267406182083631260673791492331445054932431574015057509043300671090643959319044929959,38182514090475191950812144368367312281298618837806811965775042396130964366559615282408175715751780182462239455657,568963797081648124155782973241635413504537547328139623337561079749483987233879183488218440166816255949226,171958756179495755553803313092351776780273712007429562851052702924554231754141031472507893574238360009393434336547047422820465067,523346077309954652230031943862109779742756411077699679973603962351329768791741729818056836048362681724097221808470444,72302195819535374948782856357892356069695333568277086693604049916371569463351788274593972244376472873862411958701,38182514090475191950909927068706632023600892183546685470723645047382380427704637609006805938048712515433286187438,523346077309943452958106456948490250341036442036425235140702846593067781691786986390442867230064073687044388181621167,38182514090475191950909927068706632023600892183541748153509096519912754123459707215142739805277085228771076848049,568963797248530267937629417130134536870080954987606675368611513922027814189026211369233442004565007382962,8478221253777267139393489979677330385165111190897943060779461475573770799979201874802467796007347,2662075681685684695470428219594894841397437856607904348314013979617894225620703039270235015299899013075506398111751523425291599985077,20991059107636591832393259822879530036681192538971927522051978484018790842545343023242015510295635095842462585560228264262076,112906035626915327067361894210341945011347985583716176319746673437826734502474212521032125,1496454774608204464511978438566686694120649229806684705997785888045542,8478221253777267206093353429178288102373909016189907584625796650136824118000144510568437819488744,4660951425692861433084174116758422028738358619828497119810641389644532923808333667282392243839360661532555755,1408686130622429231959382311613809219583704747151886578723357811219670516499066191563305079033663574008401743721113692369792467581421,72302195819535374948782856357892356065171983929995329552316995321766777496858684877029746478095965028907292408303,18418250380649432011517205115320818,8478221253777267139393489979677315574820552715134220504660121866096592270783660783976999257487861,16718699344929994092029348433230162963837326283739692565558020744616151322736679115443266392010252247005317009859631658810145810474449407]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 267701202786077810649893053881496916132905751296249948919004383139564533834063716735161720510462344640148464005501926834193817205115439815286248865770748235807661809339304721720980780192804175960684383208841815400929318760580832273192955193600583679784260757748652454912541934316873493317020301518406603100617913555966567344097304065623125636736735508096748939280054196658886215158688133458945607286996232567380490303400071005112602380216256622863902141495624423758243255707224308129873501175567301348741719260550273101729279740666023700006711590785529808722763816747599665087586483318592763193154960929822644597735375702527878754749515598758191654002166358643761391083303892004559800264809581270740345213464014098076353441779140461950949384003243237914011857651544179684078732990744667025630956705592779048710210083138111891922045616782928904984467183085569862892095348357674813569761016603607277365526599279943451672904687325484662242432808327288191590504005663768988579868232966702631024577087452271224087532698192294087747960816959859116948144085947187106888680535744980065178295194892491671381308041302752420005737881790230831399281146929078812345572851951988425644837370521459966657597072125959855167943811272829666539510933862892835261937957282811375417889422704874374404982747322688637026110092770866733140937849763478395847828091747146698753798554804093488636871541250146377083220019038168770204214948113783921895011479682797968548589236975624882191917189645012581957550307376398132070874706786301352553064628418774097559316309643155497825062265403027126723873158141402743667465846624909708974023901282372885923984297604776277581099465005452310296086805390098285746998140038644556126998730403861382631897712272738814897321526179028015603639699493391456353693262859864609875236198357355708065547355043773101946810915797744750039240052772533694291566863443976904990037256752934936984922065496818448838600604810829567301902130857225678894385473071800985945223185151638633939548335426624428580350214830042132603744275810298563382362524456499356072769070141542516758730397632586705684352006627287265411214342825505432873002087504788984310302375006838566819665581564290403484052863430529926135390639344661839978036561697784190900308400409594092315946039649430806583733792725470208038960802581003237934600469809422515771648731453480541360708105219222276430835392324983259989488639846634298988874757894691531940681104165598693786338574338422853159130094349863052053234382620364374278563694755929163097746250814056745635801409381091883794511445426841571368943791459217051034625921578431034304933623716188908024269236493344645249255451067335527228412195168177235837243593397829268722968057519397728597672143140117064277446163161123480661095060535410078697378721850153907572994113801768715786861642762393350639794945300208008450937709234684892163667578255777938781162494884052959259106944207801144313705140906987358785434444944846768078926174077995590423166366048444925367042612010390062877644166646754552872821217865535611382819839130059357439472498439474425154318568784611944275517396971957343372595889505592050050381531074517)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [126335341539640234997771531040628486496516357587787814507784205866229294796713256542124918]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 375 s21 14848 (Replay.Compact.unpack 375 14848 221799169301146175954610663737803082986599968006662409157976758692525880489008683244145408564510399848542985077830127213161611487282079258854542571726915302676877932247424118633676974097058233172347697479132679008374976073258777262908840327347673842274654948458643082064285211534276178401860439870757034453252617141537182744205068425964752002562531210212116186716983302844740079038141898285948909793625850820975380598534926263505593758104330427145278578127232317426303548387465674693171182006822209194929860863704123941296616704151555607356676588945820860273328329224722453968621337851352013025534311454180170307399294602255218573437018781702324185760752473466004831000731411371173609370450381230379011483279929480671944660080212278313534122891103777809345804298098112495838143387763810563736896682008740313350606923649881811525298575450364123261653898519677375407709464382856208717790638927713908928302446329513746558228323525148272822769396762727012083321270380333599700895350526608906899083318017368574630581116383726190505947211917110939683332937586696264391481632275055032434223966561521180623637742346716859681724774382001569248272359918647271060546429676865002406629215363327904999282827155128306599823699876779615052398856062167089294752000741602891574115855427481863185209688541854625115222781137314955901477543377973351948985626238714621551310831537488273934961327432091937407157573868804019826246327291024210550165360976921971150314697360938257674737382258284003065553149114033364492133255893031609045630190306741224545458807470861798976516446731958831947912933414065996006149995058771130736780196836425635722092482414711756983287520302603358884500677657292126973958366077626559392067810649261049488911058564977067036846007626167944959589658207129101166662484030602863660554328797515652736200684364276214962499182160405428036297621139657639183394254392523468285640092388006706015550329076638941250521467355554965869698572798241046622582517653050504019983403644342767803402163438013057472874420772555443116866865310885885619842556485673120234805361153804021732124877927802105070149571709192)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634385750201330966192742698795643895389471368119733245444104 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))) 15222
  rw [show get s22 15222 = 32566525367594646634385750201330966192742698795643895389471368119733245444104 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634385750201330966192742698795643895389471368119733245444104)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b36 : f 36 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b60 : f 60 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634385750201330966192742698795643895389471368119733245444104 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634385750201330966192742698795643895389471368119733245444104 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=72 ∨ z.val=99 ∨ z.val=113 ∨ z.val=121 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b49,b56,b60,b61,b62,b63,b65,b76,b77,b84,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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

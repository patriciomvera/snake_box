import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4243717) (leaf 4342021)) (.fork (leaf 39033669476355) (leaf 39034206347267))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 40133315338245))) (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 44535120011273) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 24740957888517) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43433863553039) (leaf 44535522664463))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18143082831881) (.fork (leaf 44532435656719) (leaf 79716807745551))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4342033))) (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 29139004465157) (leaf 46732801122309))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 688339999733882083300511727622) (.fork (leaf 4210967) (leaf 4260119))) (.fork (.fork (leaf 4342039) (leaf 84114854322199)) (.fork (leaf 84114854322197) (leaf 84118612484121)))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4374811))) (.fork (.fork (leaf 51129237069845) (leaf 18144022454295)) (.fork (leaf 17044242358287) (leaf 35736342749209))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35736342749201) (.fork (leaf 35736342732817) (leaf 35736342700049))) (.fork (.fork (leaf 53330676293649) (leaf 54428443107331)) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 34638307647527)) (.fork (leaf 4210983) (leaf 95111044505643))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (leaf 95111044505637))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453)))) (.fork (.fork (.fork (leaf 61026049777679) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358447) (.fork (leaf 4374831) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 35737416605713)) (.fork (leaf 32439284441139) (leaf 31339772813363)))) (.fork (.fork (.fork (leaf 64324987412501) (leaf 99513654485043)) (.fork (leaf 99513654517813) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 66528305684533)) (.fork (leaf 4243765) (leaf 767577834835439090877182820374))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276886) (leaf 35738356228151))) (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 66524279136309) (leaf 35737953558553)))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 66524816023577) (leaf 70926620696633)) (.fork (leaf 67624193450011) (leaf 35738222026797))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (leaf 69823350956079)))) (.fork (.fork (leaf 69823216705591) (.fork (leaf 69823216607263) (leaf 70927023349823))) (.fork (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4358465)))) (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 55531042054213)) (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48933972287557) (.fork (leaf 4342085) (leaf 47834058006599))) (.fork (.fork (leaf 43435608825863) (leaf 56629748359175)) (.fork (leaf 44535523123271) (leaf 48933703852101)))) (.fork (.fork (.fork (leaf 57729796874309) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115899509319876720771140)) (.fork (leaf 66527500640329) (leaf 4227401))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (.fork (leaf 4342089) (leaf 817101480593356629586108497930)) (.fork (leaf 4309323) (leaf 827006209981051255051862458382)))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209981051255601953849414) (leaf 44535523123217))) (.fork (.fork (leaf 66528305946709) (leaf 48934106603593)) (.fork (leaf 66526426882133) (leaf 66526426882121))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426767385))) (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072629275) (leaf 861672761804897222335639683100)))) (.fork (.fork (.fork (leaf 4342109) (leaf 69825364418639)) (.fork (leaf 866625126424957557949212508190) (leaf 4211039))) (.fork (.fork (leaf 4391263) (leaf 4366867)) (.fork (leaf 124801482793059) (leaf 876496006111077417330701516834))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 59930430972003)) (.fork (leaf 57731273482279) (leaf 66527500755017)))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 61030211084387)) (.fork (leaf 67627146567755) (leaf 68726792478765))) (.fork (.fork (leaf 68726792429613) (leaf 69826438324303)) (.fork (leaf 69826438291535) (leaf 69826438291503))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 55, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826438094895) (.fork (leaf 4334095) (leaf 65428794531939))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159669)) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528305913909) (leaf 68727329169461))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377399)) (.fork (leaf 69827109511271) (leaf 69827109511255))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (leaf 4325753))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827377979507))) (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739)))) (.fork (.fork (leaf 137997233119347) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 68727732084845) (leaf 940910596906454227163330347068))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989))) (.fork (.fork (leaf 70927023825007) (leaf 69827243728959)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071)))) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841401)) (.fork (leaf 70927023841345) (leaf 70927023808577))) (.fork (.fork (leaf 70926889590849) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4473221) (leaf 4571525)) (.fork (leaf 91818415939715) (leaf 83022725570691))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 4505991) (leaf 84122371432583)) (.fork (leaf 92918464454791) (leaf 92919001325703)))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (leaf 92919001391241))) (.fork (.fork (leaf 88520954880137) (leaf 101716168220809)) (.fork (leaf 85221614641283) (leaf 94018647187587))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 985462536780692576485103419406)) (.fork (leaf 131405532487823) (leaf 4489615))) (.fork (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990414902064898750246649168008))) (.fork (.fork (leaf 4424081) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (.fork (leaf 116008879808643) (leaf 99516339658901)) (.fork (leaf 99516071190661) (leaf 117108257235077))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 118208171548823) (leaf 118207768879239))) (.fork (.fork (leaf 119311441272983) (leaf 88520954929289)) (.fork (leaf 101715631349911) (leaf 88520954912793)))) (.fork (.fork (.fork (leaf 119307280490633) (leaf 119307280490521)) (.fork (leaf 119307817394313) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 108, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 1010224360840251973481320841352) (leaf 123709622067353))) (.fork (.fork (leaf 4424089) (leaf 4473241)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 4489629) (leaf 123705863954585)) (.fork (leaf 123705863938201) (leaf 123705863905425))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734)) (.fork (leaf 4407719) (leaf 4456871))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555175) (.fork (leaf 4571559) (leaf 128104447402121))) (.fork (.fork (leaf 128104447385737) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113))) (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4555177))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571561) (.fork (leaf 1054795642494563965795006758954) (leaf 4440491))) (.fork (.fork (leaf 4489643) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 97318390243373)))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109))) (.fork (.fork (leaf 4571565) (leaf 131403384971431)) (.fork (leaf 131403384938639) (leaf 131403384741935)))) (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 97318524526761) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 132503030833297))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)))) (.fork (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4473269) (leaf 4522421))) (.fork (.fork (leaf 4555189) (leaf 4571573)) (.fork (leaf 106115288703129) (leaf 101716973658265))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 136901614182553))) (.fork (.fork (leaf 138001394393243) (leaf 138001260044443)) (.fork (leaf 103916399665325) (leaf 139100906021037)))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 139100905971885)) (.fork (leaf 139100905906333) (leaf 1104319288916514748262704726078))) (.fork (.fork (leaf 4489663) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124807926014083))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 4424133)) (.fork (leaf 4473285) (leaf 4538821)))) (.fork (.fork (.fork (leaf 4587973) (leaf 118211393151111)) (.fork (leaf 1124119076506712518494186946630) (leaf 122609976598727))) (.fork (.fork (leaf 4587975) (leaf 120410416455883)) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4538827))) (.fork (.fork (leaf 4587979) (leaf 112713566560397)) (.fork (leaf 121510062301381) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077)) (.fork (leaf 4424141) (leaf 4440525))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4587981))) (.fork (.fork (leaf 131406606491851) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)))) (.fork (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 123710025113807) (leaf 132507191877839))) (.fork (.fork (leaf 4506063) (leaf 123709085573325)) (.fork (leaf 132505178595533) (leaf 114912858316945))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473))) (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 132506252353681)))) (.fork (.fork (.fork (leaf 141303419248849) (leaf 120410953392339)) (.fork (leaf 133605092925651) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876)) (.fork (leaf 4473301) (leaf 4522453))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538837) (.fork (leaf 4587989) (leaf 135804653068499))) (.fork (.fork (leaf 135804653068439) (leaf 1163737994057491022556762914902)) (.fork (leaf 123710025179351) (leaf 123709622509781)))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026649) (leaf 136904298930329))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 121510733373595) (.fork (leaf 122610245001371) (leaf 138003676356763))) (.fork (.fork (leaf 138003407790235) (leaf 123709890977997)) (.fork (leaf 121510733455565) (leaf 139103053766869)))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 139103053717709))) (.fork (.fork (leaf 141304224555229) (leaf 123710025195735)) (.fork (leaf 123710025162959) (leaf 123710025162911))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123710025097375) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (leaf 4522465))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 127008828317795) (leaf 127008828055651))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 1198399711211152762293703704676)) (.fork (leaf 4588005) (leaf 131407277777123))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526567) (leaf 135805190037671))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388457)) (.fork (leaf 136904835899561) (leaf 136905372803241)))) (.fork (.fork (.fork (leaf 141303956250857) (leaf 138004750229731)) (.fork (leaf 131407411962059) (leaf 138004481728715))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639725)) (.fork (leaf 132507057823917) (leaf 139104396091565))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507057627309) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (leaf 132507192058063)))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 1223161534422098876556561989742) (leaf 4407791))) (.fork (.fork (leaf 4456943) (leaf 141303419363561)) (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (leaf 4555249))) (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (leaf 138005287166179))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135805995344051) (.fork (leaf 138005018599603) (leaf 139104933028083))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 141304224751861) (leaf 136905775440087))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 1242968575382764907675556167798) (leaf 4588023))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (leaf 4588025))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163835) (leaf 139105067163771))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4489725)))) (.fork (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4588029) (leaf 4432411))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224686305) (leaf 141303956250849))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051)))) (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1777753) (leaf 1810525))) (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1892455))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 137998441078801) (leaf 99516070404121))) (.fork (.fork (leaf 117108256710681) (leaf 137998977949721)) (.fork (leaf 138003004481621) (leaf 9664815120))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 11 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 25 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 11 41 (by decide)),(uniqueC h sub rfl (by decide) 11 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825564750))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (.fork (leaf 16912572540) (leaf 9866182672)) (.fork (leaf 10939924496) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 13087408144) (leaf 112159850332176))))) :=
  ⟨⟨⟨(jointC h 4 0 37 0 (by decide)),⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩,⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976))) (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 13691412556) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 16644202616) (leaf 16912638076))))) :=
  ⟨⟨⟨(jointC h 7 0 38 0 (by decide)),⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩,⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 26 0 (by decide)),⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩,⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080930868) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (.fork (leaf 13825761358) (leaf 14362632278)) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (.fork (leaf 16644333688) (leaf 16912769148)) (.fork (leaf 98967723868206) (leaf 11677491246))) (.fork (.fork (leaf 112161863598126) (leaf 131953073193006)) (.fork (leaf 138550143057966) (leaf 100067638165556))))) :=
  ⟨⟨⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 1 42 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080144436) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (.fork (leaf 117659824472116) (leaf 131953475846196)) (.fork (leaf 136351522422836) (leaf 138550545711156)))) (.fork (.fork (.fork (leaf 12214362166) (leaf 112162400469046)) (.fork (leaf 113261912113206) (leaf 117659958689846))) (.fork (.fork (leaf 131953610063926) (leaf 136351656640566)) (.fork (leaf 138550679928886) (leaf 13690830915))))) :=
  ⟨⟨⟨(jointC h 25 0 32 0 (by decide)),⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩,⟨(jointC h 26 0 61 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (.fork (leaf 14227767363) (leaf 14362001475)) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (.fork (leaf 16643981379) (leaf 16913031292)) (.fork (leaf 113263388508236) (leaf 116561923440716))) (.fork (.fork (leaf 131955086458956) (leaf 136353133035596)) (.fork (leaf 138552156323916) (leaf 116562057658446))))) :=
  ⟨⟨⟨(jointC h 32 1 37 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩,⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩,⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117661569302606) (.fork (leaf 131955220676686) (leaf 136353267253326))) (.fork (.fork (leaf 138552290541646) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836)))) (.fork (.fork (.fork (leaf 131955757547606) (leaf 136353804124246)) (.fork (leaf 138552827412566) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 2236427) (leaf 2236555))))) :=
  ⟨⟨⟨(jointC h 38 0 42 0 (by decide)),⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩,⟨(jointC h 42 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 55 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179))) (.fork (.fork (leaf 2695307) (leaf 3285131)) (.fork (leaf 3350667) (leaf 3481739)))) (.fork (.fork (.fork (leaf 3580043) (leaf 3776523)) (.fork (leaf 3776651) (leaf 3940491))) (.fork (.fork (leaf 4071563) (leaf 4169867)) (.fork (leaf 20872036368) (leaf 21543125008))))) :=
  ⟨⟨⟨(endpointC h 4 0 31 0 (by decide)),⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩,⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 61 1 (by decide))⟩,⟨(endpointC h 7 0 26 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301221392) (.fork (leaf 25703874576) (leaf 27448705040))) (.fork (.fork (leaf 28522446864) (leaf 28925100048)) (.fork (leaf 29327753232) (leaf 30938365968)))) (.fork (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 34159591440) (leaf 2531475))) (.fork (.fork (leaf 2629779) (leaf 3088531)) (.fork (leaf 3121299) (leaf 3137683))))) :=
  ⟨⟨⟨(endpointC h 7 0 59 0 (by decide)),⟨(endpointC h 7 0 62 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩,⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3350675) (.fork (leaf 3580051) (leaf 3842195))) (.fork (.fork (leaf 3940499) (leaf 4071571)) (.fork (leaf 4137107) (leaf 2236451)))) (.fork (.fork (.fork (leaf 2236579) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2695203))) (.fork (.fork (leaf 2695331) (leaf 3088547)) (.fork (leaf 3285155) (leaf 3481763))))) :=
  ⟨⟨⟨(endpointC h 8 1 11 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3514531) (.fork (leaf 3580067) (leaf 3776547))) (.fork (.fork (leaf 3776675) (leaf 3940515)) (.fork (leaf 4071587) (leaf 4169891)))) (.fork (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 30938611758) (leaf 33354530862))) (.fork (.fork (leaf 18322194484) (leaf 21543419956)) (.fork (leaf 22080290868) (leaf 22482944052))))) :=
  ⟨⟨⟨(endpointC h 16 1 21 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩,⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25704169524) (.fork (leaf 26912129076) (leaf 30938660916))) (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 18322210870) (leaf 21543436342)))) (.fork (.fork (.fork (leaf 22080307254) (leaf 25301532726)) (.fork (leaf 26912145462) (leaf 30938677302))) (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 2236483) (leaf 2236611))))) :=
  ⟨⟨⟨(endpointC h 25 0 62 0 (by decide)),⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235))) (.fork (.fork (leaf 2695363) (leaf 2744387)) (.fork (leaf 3088451) (leaf 3285059)))) (.fork (.fork (.fork (leaf 3285187) (leaf 3350595)) (.fork (leaf 3481795) (leaf 3580099))) (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 3940419) (leaf 3940547))))) :=
  ⟨⟨⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 11 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4169795))) (.fork (.fork (leaf 4169923) (leaf 18322391116)) (.fork (leaf 20335657036) (leaf 20738310220)))) (.fork (.fork (.fork (leaf 20872527948) (leaf 21543616588)) (.fork (leaf 25301712972) (leaf 25704366156))) (.fork (.fork (leaf 26912325708) (leaf 27449196620)) (.fork (leaf 28522938444) (leaf 32281034828))))) :=
  ⟨⟨⟨(endpointC h 32 0 55 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩,⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 26 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩,⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 62 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 11 1 (by decide))⟩,⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354776652) (.fork (leaf 33891647564) (leaf 34160083020))) (.fork (.fork (leaf 18322407502) (leaf 21543632974)) (.fork (leaf 25301729358) (leaf 27449213006)))) (.fork (.fork (.fork (leaf 28522954830) (leaf 29328261198)) (.fork (leaf 30938873934) (leaf 32281051214))) (.fork (.fork (leaf 33354793038) (leaf 33891663950)) (.fork (leaf 34160099406) (leaf 18322456660))))) :=
  ⟨⟨⟨(endpointC h 37 0 55 1 (by decide)),⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩,⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩,⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543682132) (.fork (leaf 22080553044) (leaf 26912391252))) (.fork (.fork (leaf 30938923092) (leaf 21543698518)) (.fork (leaf 30938939478) (leaf 18322686064)))) (.fork (.fork (.fork (leaf 20872822896) (leaf 21543911536)) (.fork (leaf 22080782448) (leaf 22483435632))) (.fork (.fork (leaf 25302007920) (leaf 26912620656)) (.fork (leaf 27449491568) (leaf 28523233392))))) :=
  ⟨⟨⟨(endpointC h 41 0 31 0 (by decide)),⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 26 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩,⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩,⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29328539760) (.fork (leaf 30939152496) (leaf 31476023408))) (.fork (.fork (leaf 32281329776) (leaf 33355071600)) (.fork (leaf 33891942512) (leaf 34160377968)))) (.fork (.fork (.fork (leaf 18322751608) (leaf 21543977080)) (.fork (leaf 22080847992) (leaf 22483501176))) (.fork (.fork (leaf 26912686200) (leaf 30939218040)) (.fork (leaf 32281395320) (leaf 33355137144))))) :=
  ⟨⟨⟨(endpointC h 55 0 25 1 (by decide)),⟨(endpointC h 55 0 37 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩,⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩,⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩,⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322784380) (.fork (leaf 20336050300) (leaf 20872921212))) (.fork (.fork (leaf 21544009852) (leaf 25302106236)) (.fork (leaf 25704759420) (leaf 26912718972)))) (.fork (.fork (.fork (leaf 27449589884) (leaf 28523331708)) (.fork (leaf 28791767164) (leaf 29328638076))) (.fork (.fork (leaf 30939250812) (leaf 31610339452)) (.fork (leaf 32281428092) (leaf 33355169916))))) :=
  ⟨⟨⟨(endpointC h 61 0 7 0 (by decide)),⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩,⟨(endpointC h 61 0 62 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩,⟨(endpointC h 61 0 21 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 42 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4243717) (leaf 4342021)) (.fork (leaf 39033669476355) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 40133315338245))) (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 44535120011273) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 24740957888517) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43433863553039) (leaf 44535522664463)))))) (.fork (.fork (.fork (.fork (leaf 18143082831881) (.fork (leaf 44532435656719) (leaf 79716807745551))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4342033))) (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 29139004465157) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 688339999733882083300511727622) (.fork (leaf 4210967) (leaf 4260119))) (.fork (.fork (leaf 4342039) (leaf 84114854322199)) (.fork (leaf 84114854322197) (leaf 84118612484121)))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4374811))) (.fork (.fork (leaf 51129237069845) (leaf 18144022454295)) (.fork (leaf 17044242358287) (leaf 35736342749209))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342749201) (.fork (leaf 35736342732817) (leaf 35736342700049))) (.fork (.fork (leaf 53330676293649) (leaf 54428443107331)) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 34638307647527)) (.fork (leaf 4210983) (leaf 95111044505643))) (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (leaf 95111044505637))))) (.fork (.fork (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453)))) (.fork (.fork (.fork (leaf 61026049777679) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 4210991)))))) (.fork (.fork (.fork (.fork (leaf 4358447) (.fork (leaf 4374831) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 35737416605713)) (.fork (leaf 32439284441139) (leaf 31339772813363)))) (.fork (.fork (.fork (leaf 64324987412501) (leaf 99513654485043)) (.fork (leaf 99513654517813) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 66528305684533)) (.fork (leaf 4243765) (leaf 767577834835439090877182820374))))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276886) (leaf 35738356228151))) (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 66524279136309) (leaf 35737953558553)))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 66524816023577) (leaf 70926620696633)) (.fork (leaf 67624193450011) (leaf 35738222026797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 69823350956087) (leaf 69823350956079)))) (.fork (.fork (leaf 69823216705591) (.fork (leaf 69823216607263) (leaf 70927023349823))) (.fork (.fork (leaf 35738356228129) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))))) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4358465)))) (.fork (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 55531042054213)) (.fork (leaf 46734143692805) (leaf 802244386511814693860875452420)))))) (.fork (.fork (.fork (.fork (leaf 48933972287557) (.fork (leaf 4342085) (leaf 47834058006599))) (.fork (.fork (leaf 43435608825863) (leaf 56629748359175)) (.fork (leaf 44535523123271) (leaf 48933703852101)))) (.fork (.fork (.fork (leaf 57729796874309) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115899509319876720771140)) (.fork (leaf 66527500640329) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (.fork (leaf 4342089) (leaf 817101480593356629586108497930)) (.fork (leaf 4309323) (leaf 827006209981051255051862458382)))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209981051255601953849414) (leaf 44535523123217))) (.fork (.fork (leaf 66528305946709) (leaf 48934106603593)) (.fork (leaf 66526426882133) (leaf 66526426882121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426767385))) (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072629275) (leaf 861672761804897222335639683100)))) (.fork (.fork (.fork (leaf 4342109) (leaf 69825364418639)) (.fork (leaf 866625126424957557949212508190) (leaf 4211039))) (.fork (.fork (leaf 4391263) (leaf 4366867)) (.fork (leaf 124801482793059) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 59930430972003)) (.fork (leaf 57731273482279) (leaf 66527500755017)))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 61030211084387)) (.fork (leaf 67627146567755) (leaf 68726792478765))) (.fork (.fork (leaf 68726792429613) (leaf 69826438324303)) (.fork (leaf 69826438291535) (leaf 69826438291503)))))) (.fork (.fork (.fork (.fork (leaf 69826438094895) (.fork (leaf 4334095) (leaf 65428794531939))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159669)) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528305913909) (leaf 68727329169461))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377399)) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))) (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (leaf 4325753))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827377979507))) (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739)))) (.fork (.fork (leaf 137997233119347) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 68727732084845) (leaf 940910596906454227163330347068))))) (.fork (.fork (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989))) (.fork (.fork (leaf 70927023825007) (leaf 69827243728959)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071)))) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841401)) (.fork (leaf 70927023841345) (leaf 70927023808577))) (.fork (.fork (leaf 70926889590849) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (leaf 4571523)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4473221) (leaf 4571525)) (.fork (leaf 91818415939715) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 4505991) (leaf 84122371432583)) (.fork (leaf 92918464454791) (leaf 92919001325703)))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (leaf 92919001391241))) (.fork (.fork (leaf 88520954880137) (leaf 101716168220809)) (.fork (leaf 85221614641283) (leaf 94018647187587))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 985462536780692576485103419406)) (.fork (leaf 131405532487823) (leaf 4489615))) (.fork (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990414902064898750246649168008))) (.fork (.fork (leaf 4424081) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (.fork (leaf 116008879808643) (leaf 99516339658901)) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 118208171548823) (leaf 118207768879239))) (.fork (.fork (leaf 119311441272983) (leaf 88520954929289)) (.fork (leaf 101715631349911) (leaf 88520954912793)))) (.fork (.fork (.fork (leaf 119307280490633) (leaf 119307280490521)) (.fork (leaf 119307817394313) (leaf 1010224360840251973481186525208))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 1010224360840251973481320841352) (leaf 123709622067353))) (.fork (.fork (leaf 4424089) (leaf 4473241)) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 4489629) (leaf 123705863954585)) (.fork (leaf 123705863938201) (leaf 123705863905425)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734)) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4555175) (.fork (leaf 4571559) (leaf 128104447402121))) (.fork (.fork (leaf 128104447385737) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113))) (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4555177)))))) (.fork (.fork (.fork (.fork (leaf 4571561) (.fork (leaf 1054795642494563965795006758954) (leaf 4440491))) (.fork (.fork (leaf 4489643) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 97318390243373)))) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (leaf 130304812884013))))) (.fork (.fork (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109))) (.fork (.fork (leaf 4571565) (leaf 131403384971431)) (.fork (leaf 131403384938639) (leaf 131403384741935)))) (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 97318524526761) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 132503030833297))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)))) (.fork (.fork (.fork (leaf 136905640845493) (leaf 4424117)) (.fork (leaf 4473269) (leaf 4522421))) (.fork (.fork (leaf 4555189) (leaf 4571573)) (.fork (leaf 106115288703129) (leaf 101716973658265))))) (.fork (.fork (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 136901614182553))) (.fork (.fork (leaf 138001394393243) (leaf 138001260044443)) (.fork (leaf 103916399665325) (leaf 139100906021037)))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 139100905971885)) (.fork (leaf 139100905906333) (leaf 1104319288916514748262704726078))) (.fork (.fork (leaf 4489663) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 4424133)) (.fork (leaf 4473285) (leaf 4538821)))) (.fork (.fork (.fork (leaf 4587973) (leaf 118211393151111)) (.fork (leaf 1124119076506712518494186946630) (leaf 122609976598727))) (.fork (.fork (leaf 4587975) (leaf 120410416455883)) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4538827))) (.fork (.fork (leaf 4587979) (leaf 112713566560397)) (.fork (leaf 121510062301381) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077)) (.fork (leaf 4424141) (leaf 4440525)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4587981))) (.fork (.fork (leaf 131406606491851) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)))) (.fork (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 123710025113807) (leaf 132507191877839))) (.fork (.fork (leaf 4506063) (leaf 123709085573325)) (.fork (leaf 132505178595533) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473))) (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 132506252353681)))) (.fork (.fork (.fork (leaf 141303419248849) (leaf 120410953392339)) (.fork (leaf 133605092925651) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876)) (.fork (leaf 4473301) (leaf 4522453)))))) (.fork (.fork (.fork (.fork (leaf 4538837) (.fork (leaf 4587989) (leaf 135804653068499))) (.fork (.fork (leaf 135804653068439) (leaf 1163737994057491022556762914902)) (.fork (leaf 123710025179351) (leaf 123709622509781)))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026649) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 121510733373595) (.fork (leaf 122610245001371) (leaf 138003676356763))) (.fork (.fork (leaf 138003407790235) (leaf 123709890977997)) (.fork (leaf 121510733455565) (leaf 139103053766869)))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 139103053717709))) (.fork (.fork (leaf 141304224555229) (leaf 123710025195735)) (.fork (leaf 123710025162959) (leaf 123710025162911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025097375) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (leaf 4522465))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 127008828317795) (leaf 127008828055651))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 1198399711211152762293703704676)) (.fork (leaf 4588005) (leaf 131407277777123))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526567) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388457)) (.fork (leaf 136904835899561) (leaf 136905372803241)))) (.fork (.fork (.fork (leaf 141303956250857) (leaf 138004750229731)) (.fork (leaf 131407411962059) (leaf 138004481728715))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639725)) (.fork (leaf 132507057823917) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507057627309) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (leaf 132507192058063)))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 1223161534422098876556561989742) (leaf 4407791))) (.fork (.fork (leaf 4456943) (leaf 141303419363561)) (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (leaf 4555249))) (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 135805995344051) (.fork (leaf 138005018599603) (leaf 139104933028083))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 141304224751861) (leaf 136905775440087)))))) (.fork (.fork (.fork (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 1242968575382764907675556167798) (leaf 4588023))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (leaf 4588025))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163835) (leaf 139105067163771))))) (.fork (.fork (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4489725)))) (.fork (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4588029) (leaf 4432411))) (.fork (.fork (leaf 141304224751857) (leaf 141304224751841)) (.fork (leaf 141304224686305) (leaf 141303956250849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1400875)) (.fork (leaf 1450033) (leaf 1515577))))) (.fork (.fork (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051)))) (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1777753) (leaf 1810525))) (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (.fork (leaf 2105473) (leaf 84122370514961)) (.fork (leaf 137998441078801) (leaf 99516070404121))) (.fork (.fork (leaf 117108256710681) (leaf 137998977949721)) (.fork (leaf 138003004481621) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825564750))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (.fork (leaf 16912572540) (leaf 9866182672)) (.fork (leaf 10939924496) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 13087408144) (leaf 112159850332176))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976))) (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 13691412556) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 16644202616) (leaf 16912638076))))) (.fork (.fork (.fork (leaf 12080930868) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (.fork (leaf 13825761358) (leaf 14362632278)) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (.fork (leaf 16644333688) (leaf 16912769148)) (.fork (leaf 98967723868206) (leaf 11677491246))) (.fork (.fork (leaf 112161863598126) (leaf 131953073193006)) (.fork (leaf 138550143057966) (leaf 100067638165556)))))) (.fork (.fork (.fork (.fork (leaf 12080144436) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (.fork (leaf 117659824472116) (leaf 131953475846196)) (.fork (leaf 136351522422836) (leaf 138550545711156)))) (.fork (.fork (.fork (leaf 12214362166) (leaf 112162400469046)) (.fork (leaf 113261912113206) (leaf 117659958689846))) (.fork (.fork (leaf 131953610063926) (leaf 136351656640566)) (.fork (leaf 138550679928886) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (.fork (leaf 14227767363) (leaf 14362001475)) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (.fork (leaf 16643981379) (leaf 16913031292)) (.fork (leaf 113263388508236) (leaf 116561923440716))) (.fork (.fork (leaf 131955086458956) (leaf 136353133035596)) (.fork (leaf 138552156323916) (leaf 116562057658446))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117661569302606) (.fork (leaf 131955220676686) (leaf 136353267253326))) (.fork (.fork (leaf 138552290541646) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836)))) (.fork (.fork (.fork (leaf 131955757547606) (leaf 136353804124246)) (.fork (leaf 138552827412566) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 2236427) (leaf 2236555))))) (.fork (.fork (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179))) (.fork (.fork (leaf 2695307) (leaf 3285131)) (.fork (leaf 3350667) (leaf 3481739)))) (.fork (.fork (.fork (leaf 3580043) (leaf 3776523)) (.fork (leaf 3776651) (leaf 3940491))) (.fork (.fork (leaf 4071563) (leaf 4169867)) (.fork (leaf 20872036368) (leaf 21543125008)))))) (.fork (.fork (.fork (.fork (leaf 25301221392) (.fork (leaf 25703874576) (leaf 27448705040))) (.fork (.fork (leaf 28522446864) (leaf 28925100048)) (.fork (leaf 29327753232) (leaf 30938365968)))) (.fork (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 34159591440) (leaf 2531475))) (.fork (.fork (leaf 2629779) (leaf 3088531)) (.fork (leaf 3121299) (leaf 3137683))))) (.fork (.fork (.fork (leaf 3350675) (.fork (leaf 3580051) (leaf 3842195))) (.fork (.fork (leaf 3940499) (leaf 4071571)) (.fork (leaf 4137107) (leaf 2236451)))) (.fork (.fork (.fork (leaf 2236579) (leaf 2629667)) (.fork (leaf 2629795) (leaf 2695203))) (.fork (.fork (leaf 2695331) (leaf 3088547)) (.fork (leaf 3285155) (leaf 3481763)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3514531) (.fork (leaf 3580067) (leaf 3776547))) (.fork (.fork (leaf 3776675) (leaf 3940515)) (.fork (leaf 4071587) (leaf 4169891)))) (.fork (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 30938611758) (leaf 33354530862))) (.fork (.fork (leaf 18322194484) (leaf 21543419956)) (.fork (leaf 22080290868) (leaf 22482944052))))) (.fork (.fork (.fork (leaf 25704169524) (.fork (leaf 26912129076) (leaf 30938660916))) (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 18322210870) (leaf 21543436342)))) (.fork (.fork (.fork (leaf 22080307254) (leaf 25301532726)) (.fork (leaf 26912145462) (leaf 30938677302))) (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 2236483) (leaf 2236611)))))) (.fork (.fork (.fork (.fork (leaf 2629699) (.fork (leaf 2629827) (leaf 2695235))) (.fork (.fork (leaf 2695363) (leaf 2744387)) (.fork (leaf 3088451) (leaf 3285059)))) (.fork (.fork (.fork (leaf 3285187) (leaf 3350595)) (.fork (leaf 3481795) (leaf 3580099))) (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 3940419) (leaf 3940547))))) (.fork (.fork (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4169795))) (.fork (.fork (leaf 4169923) (leaf 18322391116)) (.fork (leaf 20335657036) (leaf 20738310220)))) (.fork (.fork (.fork (leaf 20872527948) (leaf 21543616588)) (.fork (leaf 25301712972) (leaf 25704366156))) (.fork (.fork (leaf 26912325708) (leaf 27449196620)) (.fork (leaf 28522938444) (leaf 32281034828))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33354776652) (.fork (leaf 33891647564) (leaf 34160083020))) (.fork (.fork (leaf 18322407502) (leaf 21543632974)) (.fork (leaf 25301729358) (leaf 27449213006)))) (.fork (.fork (.fork (leaf 28522954830) (leaf 29328261198)) (.fork (leaf 30938873934) (leaf 32281051214))) (.fork (.fork (leaf 33354793038) (leaf 33891663950)) (.fork (leaf 34160099406) (leaf 18322456660))))) (.fork (.fork (.fork (leaf 21543682132) (.fork (leaf 22080553044) (leaf 26912391252))) (.fork (.fork (leaf 30938923092) (leaf 21543698518)) (.fork (leaf 30938939478) (leaf 18322686064)))) (.fork (.fork (.fork (leaf 20872822896) (leaf 21543911536)) (.fork (leaf 22080782448) (leaf 22483435632))) (.fork (.fork (leaf 25302007920) (leaf 26912620656)) (.fork (leaf 27449491568) (leaf 28523233392)))))) (.fork (.fork (.fork (.fork (leaf 29328539760) (.fork (leaf 30939152496) (leaf 31476023408))) (.fork (.fork (leaf 32281329776) (leaf 33355071600)) (.fork (leaf 33891942512) (leaf 34160377968)))) (.fork (.fork (.fork (leaf 18322751608) (leaf 21543977080)) (.fork (leaf 22080847992) (leaf 22483501176))) (.fork (.fork (leaf 26912686200) (leaf 30939218040)) (.fork (leaf 32281395320) (leaf 33355137144))))) (.fork (.fork (.fork (leaf 18322784380) (.fork (leaf 20336050300) (leaf 20872921212))) (.fork (.fork (leaf 21544009852) (leaf 25302106236)) (.fork (leaf 25704759420) (leaf 26912718972)))) (.fork (.fork (.fork (leaf 27449589884) (leaf 28523331708)) (.fork (leaf 28791767164) (leaf 29328638076))) (.fork (.fork (leaf 30939250812) (leaf 31610339452)) (.fork (leaf 32281428092) (leaf 33355169916)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,513829190448619188720340996,249914984625692740376979467474434691085,249914984625695158228834904699001540623,200727545178449032575217684647669960727,204715715923834479875035254791665913883,43567507215594198805125342282715169,42512821916204311943080085215842338,180786690887057399296261342489443831844,24502874215652749248897149037776935,4536095224758256227553485590568,4496476306026850073976747790377,25151990491887668129870123727786028,40161567950068951842328705229721648,334986226631124635566015799560618381361,38944762046103104174287087970193470,206045106198743160584691743550461382722,4753999269073820604872522731587,3169205089899514502266808700996,334986226631124635566015735788138664005,271180037251692689122361962511932854342,140940972103,143085244488,281815159004971260743622292214492958796,337644682622678749505226878858565652559,24989711405599679413259709092335697,147387617362,129130860629,42269670743487100654289191162679383,149531234392,146314006618,139865002075,136650199137,310729357443093595971653732,133428187238,334985983202574757716887362800646361193,24990355211791360266338923818127468,1484759985806680735895459857299617038740705919328587888,30506011848043778176203174583111794,26854801702185222375792807223038068,8028965252845045479524341615520331845220307063,212692057929625910616795628322530791545,329668097554835392535778668967513034874,212692057483959033993285395959386706093,3169281252668872079474821173462,3169205088866370713557492830507,209004190203027195483829063202642501465242642108880671530757198189,43162096766047774152942870219264366,24990355211791360284353322327609742,751328401830199965595201289394025873053751355124289936,43242750948432238402841872903016850,144701559227,329669314608361220000863092695000158672,271180037251692689122488069898568995281,30830530399284353119650688324735442,41216362200273177273388948142854613,281816538773338266188432059822844940758,203917948722632251374115810290209367255007501492969570382865248296202892941545436414906839,191982191048797369312062104463430214876595954272917799680627594432292803240825754050007512,3723878398533908730527130325467,4753999269073712500876392763868,2700651025596292902117067817181033918894557,38182514112874553384027644815468962534527481666975882437673115493353653015138780709163737164993806321516499341793,138792767970,265862475835286759219624245176182510052,32454242362093741088905258800255463,319032975336058724851748547628803035624,38944454997077333360948870497735146,25962752089563983969351706162401773,41216362196644038415075866221908462,568963797582306763291770887605380783483705953431180557242640365077257490993467523872830153353987634926064,40242836246231324739646833957540337,2911758289621937579575088452082,69453588502791748512921123805275496195017267272746303013652150371847286125267424023306800687748649460,2504627776457083889428273678758212391047672,289791500822561956476607493682885169657,149533594106,337644439194159096572332202881644892667,34887794776707811614253449079099901,25962752089563983807211123655053823]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2469807275731862319919993165433142605790172411334661646199698424864377765621791534743323886834071618977679025686422406695258979175053800422064486866966289982547446509497723278365871025891715443192721624052173731113540390956013740713779104323435245965004459743635613630739712919682271533820833033971275118174572748143869659743214478871696388826679869715364635964703152849862342503958166186115438225826740462145854357453170414561312129047344889271227657675912065609842302751570168144293578142776699188230299341373330044160254904147181465864830753974381957481973251731054010764177858843623628511960520133103848178916805119375266131088895209653779509268980376888235423535933908354762624720388554875915479433603356524138871304727173365200711270510605771625662780771568974070085081664917839573192663408914346968445045495311210575308253789243266538151376388663248223489733992885361496265978618466478373668109725781121584864284475407486336249696661110464010674803802006021190851711693994184601487335849571058503279732870395931518007035896714036493594353251693306509413616002786422361527479535718629694292850808853872659647167883964037668118011405456192137185330832184877769131860812238369815379448081546874059180128987057334718388371187860822435273183424696506128020734672283562635831594100436582809126390144535661556450168129025003624616893833811173057106958094915470719257194341566016989294007911119210867626103936295530425362727366155749731089718305753574840731402294558833773204264936795177259790069900346170669397487029635583656183954557873790866405367058362986029231133073287705327892226466031411873199768431128951132917826645599791210686456753626899580088792351375717505497260586147055954121573823229680714987784397725486319313051970665206927173049456161215436913896332643357585736570726004575582276268193840582410091704221374342838892403939378335280988897402527809166555693901568305263151883596998162768408384592558338410330321419299411180791110270614969886394145065061292139135751801801520857489236119742759958967674514429550264837116592488356213624835016564654542014278263975374432022215469454962197329770103044216839237578333212673447465053489360526752470909032361723173892465499532303335603322924110277814363067530336389689216670770812995576684604377936229499464624659033115036792834392099587149530660403934477411776630814362887954629063850322397873366175369393560017700094090977935667730387336246143115423504420309310187787726565620893884941612336256338840858639674648481898348217907666908185608444001537176903249659173259477376949845630755938565111098153847489970584134414085735536945005192587800098132942718035030587837677813627536192022812694367373434913134484496147571367650218704236399908879667107748031628592245317408403396543966455264107503100205456869644874819301330757672102274657645029819682073964679364615992046844010991941207868572727203180881476887078804990949266929535824304458277504531098019382181552519273291106392352791413963969236379813287630241006798080884178856153900522792405760204359716025223568415108775369127462821215182047167718491940086546930515387733151467026087112847197477006083164933280159399153857674179565035065375522856825780944518362159594843981599875232307864117172504814165383124501061982529649134544565271574685418456495832204274335772017440371792018245025958)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [7405832655303098032860190200639126858159774909499028279809,3961659608259324773984574607877,42594189297145527381072347183256071,4575714140242945341170752360968,329669314529129430118844100839923421706,277024464474870885120632468896536578533773956059264259362946934481023077229968961266160139,44542568424457712653901311507501581,2753282619418823563321563877902,41945152189828673927506035142103567,329668097554835392831448998308226798102,30506011848044368562085525836173847,273045878583592591983389410911362011812970306852885477623423222665877801253868694261895706,2373977959347879584934389398718513078211102,4476666848432088471460024291871,5031294213457524220588436394533,265862475865002157194043504385235358254,38944454997077333451023074685096496,380176407275923842260080016913644009504578146004177457,180786690877146625427060612515202601522,25962752089563983933327306921513524,30506011845625926320801136804270645,272548555347182807991558560534470643188870450303003555389649277107458903529275042238468672,274537848292821954560180089527057926549272274906192946259411133015031541517325175740600897,45110475893359959425771834543510086,45434994447018386152554990564086343,138791064136,138791326281,138790277706,138790801995,138792637004,138793685581,41944676733798531495709248820712014,139867361871,42269195287456958222492404841288273,145237447250,145238626899,145239806548,269067292692314298846146352926187445092166657646506695883899510850732525277768427257631317,269067292692314301496470884797442897308167257247422121367566029269206787050187308609737302,146312434263,44217970584600067152969673089552984,140939399769,142013141595,143086883420,143085048413,143086752351,143087538784,144159773281,144160363106,147384472163,147385389668,147386438245,147384996454,147385913959,148457951849,148461097578,148458738283,148459983468,148459917933,275035171529231738552010939903949295173372131456074868493185078573450439241918827764028015,44867086978116139380684467528077936,149531693681,149534315122,149533921907,149533397620,150606156405,150606615158,150605435511,150606221944,279013757420510031689253997889123861894175780662453650232708790388595715218019094768292475,279013757420510034339578529760379314110176380263369075716375308807069976990437976120398460,42269848960903835281478738002481789,43243404621879115461828206064210558,44542112777886345611356556604084863,45515668438861625791706024665813632,44866651141003547727387346268787329,44461220852975272587126889360790146,43812342201985809133755960339600003,45516064608692549449367529447625349,167501875925639862725580610421598851718,45435014256477161523720047385776775,37159692081219635016118158491751049,40242806545342526425211840545428106,3169281252668908119266956415627,3169281252668872081673844429452,4417277155666058993050818908813,3723878398533908730527935632014,3723878398533872701730916668047,3723878398533908756916214698640,3763492480381300689683561190034,3723878398533908756920510714515,3466348180898894755140371157652,4753961791930654664802058637973,4753999269073784576075503768214,3307908780684068547398021354136,3307908780684086572792720855705,4991683760158784831759117456026,4991683760158820860556136419995,3723878398533908756920509665948,3248480404358026903089242706589,3248480404358026903088705835678,5031297842006212819711761978015,3446541139975180761164048896672,4991683760158820886944415486626,4753999269073820613670764810916,4753999269073820613670763238053,4575714142308998702820921643686,4753999269073820613668615754409,4892646137688395506226247963306,4971874301383395579727426818733,3169281252668908119269104423598,3307908780684086572791647113903,3307908780684086572792722690736,3248480404358026903089244672689,3248480404357900795702069695155,281816538773338265745710202053815702196,305740695368295163999969028906449015477,41216391921713714539212265485669046,30506011848043778176238358955201207,40891843652658051479112226904380088,40891873368057206489992163032306361,40891873368057206489992155247579834,69453588515018442162208912068744495220634056211621487901412757467206217460715416789823700620293870267,980096303299369373084565040304934219289276,30506011848043777960030395153748670,26611551472501989533895802172478145,12163153798247474408329677292126417546444008922723361493700,353584789282056866021444330250694628038,9927211731229301422550642634638369432579268608871228713385480538964462389592092625310865621431857991652741835,265862395022569459364706811967606887118,30506011840787713996911619969028815,305740289611161948329642283204863234769,305740289611161949215212099532488086227,372203474579307724337596985681841820373,38944762046103104066194100110496472,212690516020836410021178806148493480665,38944762012252443301271329315492570,26611719851690145441419647567270619,30506011840787713996916018015605468,38944762012252443301271329313919709,272548555362027716455056954241426286319005048814531659567010682427163283282242243252359902,329669314529127012119054462652943700704,329669314529127012119036443856387707617,25962752094399687247816819930993378,25962752094399687247816819124769507,25962752094407951443202838046872292,253903155390880393487528392235268412133,25962752094399687139712835882324711,369545424097214182039934114227874370281,372204367015233805325378681560091398893,25962752096817538851017283140588270,311059148824479106846165886140378911473,279013757420510031689253997889123861894175780974685864406690443894047109269489439718413043,1676351158313902543541943914721561985721496803159905016,265862475865002155865607695309296112377,26611551471292768548348385963545338,41216391921715633288841700593537788,305742967057593103798700479629672977150,34238985495089327422093531833012991,37159860451945310204367207345001217,281815159004974888111430989679873495810,4991680133381362016668612301572,4728248039213607473803321072649480717419746053,225302847888253076986797246960522663379327115977255522232805199302608751313084371562828551,1481023850745019875295676635358312045744904,40891873368057206490011954241606409,4575714142308980684023291908875,212690516020829156466243086382749717261,30506011840789780032247875438809871,41216391921713714629284258033079056,41216391921714895220887385137386258,212690516020836418285482280756957942547,329669314529129426429441249515931177749,34401432955729326045929113350574871,40242836246231619401088478442165018,3248480403915305045320213467932,329669314529122175530854708355058373406,348928272010818129802198241841128772384,38944762012251852897356984680977185,200727545010089187232423986059018801955,25962128096456232452716146101064486,3049094187148236516265884678856758157972263,253903155380974455616898176337311634216,329669071219445975590504187168913101610,329669314647975300667699457731209990955,11330096293040006539402480719477573655202960173,38944762012252443247225932884710190,3248480404358008888690196353840,88431287059663199562113333663126607758584455467825,789918928026243344129705681631142200351380903371430574218779464503,397739251164516792961962811,19148842992262549350840910433325884,33330795725536205076097340199140870582637976910754615541027450151199087669928588120894,311059148814575586827084950650304992064,26611551472501694385977413647635266,269067292692314298846146352926187445092166657958738910057881164356183919329238772207752004,19148843016445345784024781799428935,289791500574969112473386983034631885641,30173958775672046240079887359151446205117239846275749141343577116683965039570582770511,615378959296248039395660626,2308641085631187082661297712012207502660436,249905249059174629048298761330619093846,25962128096455789640779783964758872,10073995642652665999296720993390759807344076342297468488245064689482425822506723291101612050248164932293235548,25962752096817538851017280993006431,212686865177196978851373818865549480800,200727545634048443732645679314963469154,25962752096817538850997489246409572,157129178440825475785569305188822543174088672088934,30506011840789780536655439535543143,10794834846150292915268020629002363708123714408,1644360053834293268931615558167771929416554,904032306555553959085484315401121974477038676600951660,329669314529127012710359081528814211949,3723877189608053087101741962095,372203474579310141894088338353777873777,3723878398533908730527935533944,289791500624483086086589599843102626682,22068856289649154070303106226590590,25962742186043669632272908510729088,252563705030939839788697532302248219521,289792230989307687936742755783931466626,99640555960142467707419937048280584291007287312212905751221125,287048352722268423352226513734218212944140815182362330716441830142134603749319016347954323652609969848860419295034699906756121480,1502723302341950000475438147745099728807613035531867018,289786957275600183955413381805773591436,350936555684355638941192705867319153550,116932263533857540553524040141639520911905914098578,7780116269235571109874057114289575718154479767872880306191174310630179417359809166117053181813069139575837590,27098557110553226165562959485932439,41216391921714895004714603023602584,354245183993957794326849152608494523290,372202663164052316589805480618274984860,25962752096817538760938691644265374,37321971167507476194809173950993312,34059296560120853477692138414199690172628879475399167861496879804851176776880541307810,153395109024460806454353872345036017044840956151936533987867874804568874422184370989565390425637000100,3723877190198438993646545802149,11280538133259982205459231384879482356524236259778277807014,212690516010925636152086164764332397479,2308629782568744379888528690664498496017323,568964344695393728546751312845117785450155107890120436477015366591574281730138478443795697122080942625708,281816538684202956582497904731738084269,212686865157322237048653658938628543406,34401432877147376757435356195066800,354245183993957793293813470082250150834,3735358751960129278122743826871424333501371842568065264635841628305236777648264120,2703702151933648721566110946234,1393964077189935845060658458560530871620542,40242836246227044608562604036068287,3238702954436786275159269186730730249525986248866677216661822362285504535729705922,25802953768161504926284425310199734819398650387646180343247153112122599171474538795972,162184233775764140360870569237741704134,25962752021862366931282220647486408,24989711445502495691963888894612425,204715715834672573900997489475398570954,30506011848043777960030392468411339,38944762012252738467188707616101324,54778730023964199513533253156406502702455783635996997988340659863766897617,22068687851210498055109441380160466,3723877190198438969444136555475,281815159004980933183323050765439996884,271179956122054274515806374113321948119,25151990531790484444603100012155864,981873342138933371907235151074264588857644951395210202,1644360053834124842595500277642556334314459,30506011848043778176238367545791452,112497825749077833014131803464053098886557636612058702289572830,329669314529118546244116246288116749280,112497825749077833014115456616538204536096332409141925940466660,40891873363218994328232227413595109,38944762031595994230822947792098278,281811264752620426047860531181550572519,281815158975264327168581900466495165416,272038417400274489283449833,6106135769308885208906601255537863297411098268583899436028,301056917490305020037829629,212686946306767692874197260480109614079]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1822524460065734440163678330608021699528254470593563338251017515895833702214722189691733178764519320536770125511817603764712054795278341505833042008769714477319717779434208019202506845029850044034431996628475054704301139775761132719105909780105854647587416996323930643258668071934614043092037934426815409733891621162519922009142847346333867049185814026910698850541415098919775081910943661430922488834733631705120269841431902608241160373844835980153095539185144099492909575458298981894590174405878774955469286917559526146641768271794853235715941429929032482157710633930460647693584616243220853336445992800075843561892970391461339230336084546602130989157172465237236884518003525164358049097490151391796163801479615783449035012932890324489261430740980347119629670772252383215526690668494306185825041041387786706927059488402963653698275269861065687235389374636387317704758567301517323920179424171900186972819326199017794860508555458688815319553176837854040849041204430455305839820911623660771267311100810115640184376581798633977870105705952784087117192549976098858954995534667723055846574363277036126241680792828174161550475712507488373377926322034259061155934105348175133503422104680852834006677756369369226845917841197941743915107668168347388136286017916734051933925725757642931620467246406442091841667382401989437978686501269926804186590890914830888585730555459539144680557427364337353937013686973406684751379798759012290604990336743064038954250937533075511019958562514065815963998532019641117703949230139612797453593453458937571524019447115651828673210327944558849061881529790908891179060608416037406791397008777446610331106713943845862184381952853370427419378625006144576073646505084022882986560995794561275201056097036411114322030555071658754821709198145295721256199691915102886640004014233391359523215167558670006901991613723962628472331089614023222617204899779194775368155234396197644257038825604909780958396422500448449504625373905811262541127288733335998077002465104553902971909957360435103745733877512682627795910677554849142805750353184669771794324731086537642724598019067044358278810393751880663134363785947158654066839104954098805539745572580391012475880751963329152210701374263683941245259823896881287718672693896195837783321642765052702355805396670823461307510194895233347902517835357557387538633892948372135776774981070078641466393514761190332876168178118044351428211056321241378036909043935506612196657959509357552418247318801423620490441769479309012748180836328046859355366238890432804397384266700840386047025237515812572404930099422820054961977145652984691332071371233803103193773765524953646518399065248411672656556194323464514277348893454905460038918148411897348879250795583952094272042679853692924033610055381511129283891131260433428214795145395638060864947738700694315336361687549586580765225816152380463284889522537181887133216912855279551226491065230925173754535268160792344582203490631880924040300256608595465499381163196177059324667934630078947120782668167715230048337099569103265849017843512116549195716456478478351991421708272184419172562661244352069598898206419427176579367871515830974180423333609862028873782554570245581308710660056291996981920760902243007353118317667284705220920763235906681525408828258176310970654268879774832592967206765919683084681949234776303883140101838377885351774708166661626835749326549789037912250358211685284152127581026631380617422112615802137898877572132625451087436504068923219593713460095286248496975853088093595276138377871870255946946585571458952821375819224796942488001170579597437527813166021587158536854508429571166533249219529775445887574056490976682697738267881997535458210506599198526768057101201604488747340684266331979658343583940044210895634291656493569554391625727232070251622043264770383129638413526265406795564295767067023014921225919026736089370753846265504821116575793433372669706020588887619372142509967120504659032121085619832666612429422248518137204046787399431980706965454656037219115179608516651655359954622421979896658906952374400547441885200596603305302465914329435331261408330094393058875052032575310355183709309971118154246722916412289583297058432037764714779126375488949826)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3724005336778040008700063388689,40242836246230291289558373325345812,3169272790188170816862733472790,289792230989302851790598324310127547415,281811021314183953288591506789509633073,4277353774342960467222728006459376275728161039111182140273026525883300286193050462851862237438416991574606513860667774006,34401264523347253393620483181909051,281815889647095639286250416464123401351,329669314529127012267511122962165535891,329669314529127012267511116365095769236,25962742190879372838667234101859508,119857585710319015125355296985217002404918193132745,271180767418438420582623331999615292698,3050580465614582504431130121579,281815889647099267244372945263656179052,30506011840787713996911622384948591,40242766921589419978316412020594033,265862475835275876673440246468148991347,126335341539640238421212988324381100649159629707986983973151901429852181567161367846786420,25962762000337853134059480454010234,30506011848043777960030401059362171,38944762046103104066176495039059325,2204199261735438755146095820293443076771429579709354248790176473673576416009194025667314226558,343615741572949244039632369337932780928,136649414017,11419206704401200025327748303118594524987528579,85178064444127090759227918082405688099050111331610770401400198,271182714648602611815201425556213863815,271182714549567408672370972777689912719,4536115777825355249546074101136,37159692092101738334143883918808466,23853123972656866553195402505590163,36835133924360283479665662222243220,36672854840491326993900825301063061,40242687689799242252896064964662678,25963197755239945819331059543709079,3169277634155644652601455580568,36672854840491326993900826643240345,5159836853209985630387390551450,41216362206318249093302270859580827,3723874771756197649870732563868,3723877189607836879129082041757,32453915507237153225034192329905566,30994037522091017821621812698256799,5476886125610784634690838173088,32453905642403350847595833983243681,5546266388730122256313482352034,5427395123654208079483262866851,5556111869978225804651614344612,5437269626206829298261298419110,5159816296010221388152397010343,5278658539781617894542712935848,4991680133381109799695511459241,2693952182761000181303219721643,3723877190198438934259764467117,30506011848043777959997407119578542,180786690877146625427060645501893744047,18724296300863455877280511752587996945271224918181593346378916012664792428633557193921790112699825,12163153803728328577565910284213934884717501319787528328626,1377018815095212671564847581162046185396555404418618803,1676260544721728072397509576487847205041532556463740340,1211817838284826833807451493486129081111915734960020516409629714921330237334713296255743898209849605100982,116932263533857536659232071598319016421005533418936,1256566253950250948898005646775728869335503902278014019057439004312345137460238934946047246286654651504057,904032306555553959089378686600246694100966922827077050,13731926382360396385415947527518626607452636124319827105211,48552154674371923908028,395349481742771762104402976893283377741083075187378708932482437912983554659773,384493973376773368783443197048718886379839014124974906053783289412241698756030,330041766593454182076880319,44217970584600067152969677655872960,3169280052007283877461758481857,5546251880586926886283386459586,10794834846150292915268020629002363706244437443,4728297049179121278206568344148675895746467268,10073995642652665999296721115037297076498978606484202327326740795407311201426044863945464750630726678361675205,38944762041267400859782167568881095,329669314529129429675545782333893776841,388070205934956382462776780,25962128096456084878763556424652237,33103021952493062383989320865027535,265865153430275555696502343447651554769,30506011840789337598651277476894163,107070290097563491870541176539561944367597178729644164179400151,1032604903337057713625513610120844867055754996660817518059443361378515434805756107832490751000673594381799,8478229413857051953381598496508731876206608821999710560488487413038277021353856470077183743301096,38944762031595994230818549208716777,1547629763457461005898489811712678171299861849355523570,168449483001661724842231993148558125880670995092989,281815159450642974103518793608595772926,110288285938221721385310607577148611216025366728743222299334143]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6648924275399630599389994394696071070470747475577300403243848686005298602309881134464307044126236615202001083912819690588602278622976230988669499588100859447695045951932534365450939048776116702551042534808397440648779729532691726217230282939780249286969870223379245539017295915046559944567472723277655056608608700118673834663120484394056053777915198376725202382763506535389040596042573943669590964631251268327735209872188362184708738551011489707486388340026508528844093781016568199647633920414701582856665232687920624541421594846095849813040357963902351154909231493392166486824687001870635181451431857287630547729256662595498966450820923202748821691529289569844391597186591539196262928793089596464424940723659077200325111544570800096553863779166730026273297163603821717886085716081598177679051920585501626476637821485873352925892381209113042660132694180836293310341029538458485161245501717186289215357687397510404451885146683977926540790938367163129486449223610098546854207736775611027013683399114463158954546501098061097853817832685901557195529390348005372903121543857733429314667653711776105607907197168727690146344094925776063655680866173878201199868145471589376439831452429319154222488739387000181333908854228125768301952003799841228599854449295569590278626618105697983855098416191366391508778646557914750648718510696632836190897231301907095541654559728021456788409945284582691978716049636603828410094884785439435059107760224452093452353156139991664959032087914717218290245487305047670380018085079288799284182691997755471596021760020311832516473106803059207503731176789483252439899090035003293311632558103257400923577476269205668246527027936709357288798109517241468181184179885366887883883562608533404373930685296021660741110198065521758073959739070353848701447087658524720349197547852485029126174583777272277830261679586492952765922959265410672738821163760490028313048554092919710229801208777415458010404443976894150534378099560763387266659428362520925077398888944959995517871985390113582727533334894738144855054851302539045318221573072516011219120691639150166425652598929235845391632295054894955976481475236010872147271245771573752039696557710850227675843558048455894402271351783506787929589414630132266082130617011772744070910432983602831864714561058312918007525753671628282919321772666131363459596819539682492115898151805552502827574562716286460595327883792259401822168243486668223775035719442812229184935404697712814805634608604872809006573221490849113000532052891604685972024311134856661594933305352007244042747322758777923726178315569389669607551285006091096375152311669810534959505545010224603955404763674235161705437251543457278173546774861642070422118320034991617827045595194909456273101230630668816594997456825190156998587661624461089005171214502581189204863144314966280984415760024518635616688700904444378533450486965544169901837492390987905026906177668875341162029926317572484138636776605442079885291612820640762658945479717641211242616655964282980020272083211152407357133441851509179421589092559374960174605696377085679138024634487335717083152254133679678645996547924041035451730912783608345027942472770748520920500327441651264402948536726538084372219266256495142197165424656)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [168449483001661724842231972592244381887296546805254,68034871043662955910692,1878273505522039561487676214185189397707641218161982875128407997899641761779746402977013044801,30506011840787713942842038577436275,1034939118742665313882876961598955445672919924386781235096382667108107125863856583320162342516,1032591779732535721449456394908962870809678521997465500763294121418722832331767996642728359385703902516875,41948588736767976602444545603507853,30506011848043777960028198278010582,22554891214652225171886366141912867,15386816557237033873548244864068628395854738261300776714114964936667754386291557128484936273893236,3723878398533908756912188168151,30506011845625926572969730588186585,126048801236874839409171534191082109466578561496982023816969123175147821735162316746175036278169507805,3179184781248341409571515668447,2308595886605814757216916190020372488525792,38944762046105465411571717782902754,2902234421972507958992662865102700430858215,2703749302401941072917420939242,10397712945570617615945725303490012755056937134997428770795,9321351819491303499392189658481025578274898050702486155527288309987085409212620243842178394574472691447306220,2285680700910427691446339945548588418153671600203096473349278387460114184352389337310356215789,18056800352136714282174006173346674734884634220653788370257634262037247158028233189914485510805486,417060498474768548746322536582412360523464216960260946549116925340109172545527,1034939117892732813243817557272740246871844998468037556889267444027813680119674750004099618808,40891873368057206489985558176897017,8478221253777267435846570928551522591904415528709355280257234904340233742333087996857736453756922,103859675922819859626257794043654716779257362692342289204844543]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 460605161340365854845541841883258950103058887666253732220606890780487644720333404927220819701650296094472441318000299311184855037606423199257405620726996399500913153142384446885750830112345354191116548693576134667447976461906620115335764331688821099637776266031388800770278368905240311228672718068268293559316656153314802096073857483515669451025596065264180902176973573528840473459684574529826531666079895932459596637691418936658268455034391221831462063778447097021115458772914746547928876972173384801104152654942890611402399161550611841438483173730909952435122704874283829508101451416947768807663195123393553014048368019034498499215335023776542345831825435474317102163920690827987402714367165747841155897391417880218404404314193725045567743334058253412135751626818041832627428346789028961191989310321694195040305554479405861399785516344839314039531671074346797348199271072706447510578840363761921534642047445014053147242214182519477206592444766348585213707128424141213262921757294896826051422215686581611858023374644229030193681911051418031253741538433030178942855987845034937645977616069403313762219677259085297276923103839180339990309169009939622731745125230632654248374053532875841165797870490436024636777883096309672280836700813215042916579017805928258314822914844288306549540532419577145912601535998237472362217936511269215189598667042780057881791778438084064650560328125971645441220812246124557583769792894381480995816478445301117577068092441993299609042059068872837503131151372353740617222498872783343629770842430713711758287080008646962804002030501184218051042867631531842853529025890887931829204914701201944712749663289071282279083752653924421579764511380495015020710371056016277561917809700514051828548259548435459733834839355344029806734657832698701522658628724512553798917496549015366370389755748908978216923517906322814994562263748118534771278310291215613997803186130324255001473350694545563866674247767621968019007656961022961492139050009895797188187715679329158330921600108388921862600406850417650483705481363919801798326376540394536215559057407844860231516569532539507637352899652043699888967074298721290311640913900895639057464810562052748060601825693023816559711365529204943686616560611022661601661645698054388201023357807744177714399914355383893636371896742077509203141567816384453828193627735106024272080381639834049785978509361345548574386087810894368921223820986592986008911431946432070345420966663115717977466076289421839811335545764556520356345160747422520052402817254050036363150417104867592987399862397028356456982790244774518763550372157116385338519741040602449803645478954350221054334080003580693528185549982537231095171186651346938621247012330130599676966063296494131582987548283183025661769584754882147307425641553391210477243337383783062117846436935978277849077985084187639257240620106678790332744725)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [168452381477782732331590647161365063434826248001540,8807608129509527480780424545293307668142639830704527951061385554443673805930989101299510452489024206679906309,1034939117892732837672466106051054918363978252404941677979807905876062188730369743897986930694,1034939117892732848529299607348032027570945570094990228110739581202521781648109449290812299271,1034940113996222162278026742324367373444137256750392155882481761349909004444849402164510529544,1034939117892732848528637039698740133447351833532211633667304274741193424538813846965327566857,1034939117892732848528195327932545537364956009157025904038347403766974519799283445415004411914,1034939117892732837669705286185993860251199194106326428065719477824449657901161435192705488907,1034939118742739422631007085361870468926205422909298806609739671366601810792268004048067172364,1034940113996296271024831730788698608450235282147352538508968152685746975154669618241445894157,8478221260739914251328528069418643010952560062482148503564406109274923091130424794193252632303630,8478221253777267495142977782963862616661626458417353482462822928234980847518422030779028335040527,1030352034990300880231682944526431317275150570281374339540669995614565079879125299254688546653940683970576,8440643870640845192185504309606154176245554243730247660336866871165629390309504591295181811195341880955574289,8478221253777267361739633816669157520818985147094337080193958130179445056303815225836132268316690,8478221257755974832868001284200115322980172108472574279740397592678815989584440965275083694741523,1034939117892732813243817557272740246773741338609794640440921385117894668787081403385564960788,1034939117892732813243817557276031657917157904530750154614773649803669357904888963068506740757,8440643870640845192185504309561690013978424824687596402093530714549973716197898614704030098936303239173838870,8440643870640845192185504309606159603999737242926908140226789153411310012340035793196621160769592251883526167,1110982845708758875285018947223107181687185157902665396199990815919695624976354795517985748653723150260248,1137859782681682866875047485728736685055986759570846195897834447286764887940445429130919557641483999320089,7339764534965777740599489293782631330465656674273275722885287065840163206848337648611708437746317603207911450,125775394896276962918899197839488998031954941158648730884639034668206078093542960841044220602277763099,9101171472046152706334875215651716649017795840231525957643584609426276285725186155563054424525703900153059356,7339764534965310485278285871123611921753936466886500369988821045796435784513012040255304230208259477998213149,1030352034990300880231682944521002790096560533077750256925731174907092374823718514732044794200856690497566,1030352035057148253826025454761970885168581163651656085947960670836235626576455126466179706592123056363551,1137860329527747009202844609655634036713745483460157063437253218599536994993642783501740919485778522347552,1110983392621605205558653349829308223149936582678237853452805243352992954121884878140233882639543524988961,1110983392621605205558289099412015898989585688401854329429762451249344893925201474421993263941772479371298,9101175952356189843936488241801715580680655511993015527458640398959848006085368592404511138137544409930602531,69453588547611017783531042149409847006917220804591198129932964423559620455776814779880022718894643236,576292523136386610608438049873401444077909939465955236981997861454319474663482594162521945129341732901369714196420645,1254326509208101673636908547895201803264182665635431928571239398600556694822673501667175946799872517675046,8440643870640845192185504309598743482534366007223139117296310845063020111290903595196656525818835440658618407,8477339848496753085966150093780459291374890111085335619564994648497766748813756568439102088140564317872920616,1110983392621605205557985542559934943883303944946812083824367125376809052992589405153081798142663982651433,566472684214308334250191818358538724242031567752585057326049263027184868718455048877391012046198302036803886049204266,8807608129509527480780424545248812744847081475845692691435049608894456345460816751195001394310340292106590251,8807608129509527480787387192042082523613626959106224520976797804854528744887917879633029154714737069053777965,329668746621658110020739245842059761729,348295136550352509404691742079052191816,11304812623905129767061876957879357759996636361775438796906,42594327971820173748910929312258197,1075146929900704348978407044187058604782375013361775513050445922812035266095414240122203542638090930166021,15386816557235698170064884544809827815744134536690479944052502954524945245768193612995967047538958,102286268687,281815159004974887521045105129060309265,281811021304280432974074240026029594916,30506011848043778176238361639622950,9101171472046152681887956761905613813371205185899284604503878064040519531366237147591049948280747585580898599,99752125782009489842670684273282452564096319592749,8458991859568465382931932840700684725000893439098890099485455666066831377052744391309524847659726608686750098,2700641055169211539279876315016958179711379,1644360053834293268934271925358578165553556,2923790512704858663867487533323059397466519,37404487252815093927437968328399256,69296061313588696372928502691469116680608920487433898750980329739938097038702210077260014963122343711368764561911,69298299774959871239681977096374829990557160180152669556362938943798436766393230039288010352030799834068233558527]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 208022758226111623205450441246963596226883024476750709137014576133190847190251104109970802253386322814634235500078825620680476993619147070402275138071520135787788934951285244448994165086967793927724715399926291209417612881748394520976613332773782333537591883823089967289726406430369589827687240553982699205739124207207097090924977907292426269361902194061825852880615620205904780195478591939539843532174312113147860681833327580534339387074466697761737488461461060168906791432256945351226270898222025035652641490888391661175930932373107908727485254600724520052655379704290171728335832931648779127950773806654790399112681102688098598698000889709906899967008765003568124827059447182030251950451409260586897017754431880282405636053601412257586207992055523545684588249971378465490936530988790144175809611807309298597510128909930984351130449646886194651920076062860973169588227781119479497535867483277043373027853430177231897550491013085665400503725306436785802400800972772091314064088093741913658002822119538257338374213908816968814565245086365929763783663661467675272267154947513902539123715805486659258646311789628103774381185922693556765953632640823924901181203444394451342069289067384934246735792023040034019238875191605840407572814838656393047477219044032860276753130983376290511571872638342816340542093568865649579924833615721718792665781859537602695587453079311400388805048387176656760134617634919883185912307628067997838182753230407883569062160320076079926913364397938146952612742465662750706659375370369329253329890720433824606485857308744794781129641644816350051341982459678687107587232920108149809157094232370323997618765243902570435053648978074877204767944764457421546111887747591929765682369410628724418304336829805530183018384509898127982012920641056478874229214353280438077249194526336619429806545277915429346315323186898827609432763482773143816549012858411856136958587402342416081701729619107068267962903500721180414706060348386860408492619773529764262580870035183703632756182321206599974062134379014193920866121643356355756355791727309083965135473273593912646695187392686180070604167238547403343432421309175460589216894459740940056406669328566511632749968895854228950874812624762193491698157035419829513279581083927977351954712059661637004835618670918006147395497177596637869150608294812490298671152829501683936585490455327822799056791312236405547004971555488866066897212087301723176243862365197574036024557447645427222830900753446605200209617375987885891875637085495524391650495318474927537660162300838179680517987801624442199432849520431231116739259638788299827360740435464837334080858429742704210003028723916284027977299650777258088014565761830026508790724061266733358876569488513687214534581190955014027053365655938557208597726598975940445130163656177204221194346375392647534374290056918411105008468757509014034364310972613459464026209136097746222024075488673288638531457965383441119907151519443210962488624812106830770828519990772623973897942065306066062858949667408512638886219436597293604991869149275778448577362842808678155960604)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [38944762046103104012139896580643490,329669071140206931710863664183571389256,25962742118342052648240021454494567,138898899253135115585206961428156087160096397270497095072757014681284110511498710478815520564357700465,69453655358318461753980967908588850117693126931759018704074081453448467035243533083974019168729471859,73348596419527750458228,4660951428153585317342534815532925863486124777251839856967206680602266041389036318830884864650071527848516470,4660951428153585317342534451282508571161923979852732327557411685150983719112876084116058038605518051871923063,4660951428153585317342534815577390025753254196294491115210542837217921715500642295422036576909110169630251896,69453588510943375198779639609503941817949243711617352967985558599930999429900334630608268920111602553,568963797081648130125786804374914339664726833655569381262855895024550550277978987242678648155481984572282,568964344695332614979630698385549169657732495092120731366886546566068908696302313275880957409551158713211,4660951428153585317342534754824522981432091311018655268732240848027052321009676279711747060309312615185750908,563979396200002139591613800237267304532506539165789997404531434722248730072238803443176507208824424108922376500124541,4559597732152700545579697946860052671864760792368080814665671760909952659718583805562402281569694682668793103089817197440,38944762012252443229207136328719233,1486422505706690099261426303436771876248450,3049090863753708684814371241263970011650947,29202624329556531123919427479081255725358873071237946004457476468184629086309045410693,5618723658711784146805758544751913010945304183958192021100121887616077660936428826797217758501001215093675263469264411528,1075147476746760331226419665426556140284606331701981157473616721373661112489692705067155996436545799789450,329669314529127012709926804134576003979,82523053139771198418622338049494404379320429803189543053930863605035227537447540212889893770176811651124427299728,30507170561130360645577832906660753,40288013329350044785557,8807608129509527480780424545248842601249813245129099946169729017453738028147627924391452181967610503076846488,30506011848043778176170189234281374,8807608129509460633406830142030198750438018782628614730691882662133292542090818491900832188154282233561684895,30506011848044368562052540487343008,28396591694181895165626876253019041,24831619322048640714350638188728338185413457683370632081640898546272094444597326289827,190364379786527528689797573576860951731489330011044,1075147476746760331226419717304123234873896419738294948733061403915718356201482468626832875607062242466726,37159741618167118958475365855632296,39667978249091662882275588792149602443461460515665188745272902964840749788514044946290684796433580302077533597222907020417962,36672854840491326993900829864467372,364893450779142356662701667380802689965,568963797081648126644524097625218492473812948789281601708224480263012284353341451715483993448654238227375,8807608129509527480787387192042081618987929792573447774328477424480248641216162679316122596452362007232453554,591068275478398207454158518855531201331552212441196101268327980463824722571675610584096209785841243882744857447963572,1229731421720799697986071131023131256685767497357683160321282049423164395540349156762270050053532632751029,131516994810661393789515964433680687901520982221257857711234621435447239724389610957255920947544267704,11330145295695090796410666288185233365271649209,4697654129345215359223823622446507459836266424549559401853444798198636444153237441181574520937377534782806971,18824324433768419273541641257098172,69453588510943374530801926088682907206198342762422902091252377828635480290794051229992823363995802558,42269215117471162128203851665415103,1110983392621605209537421366316247522533839772237715164925904834551610047689265361807508306872253448526784,271180037251692689122488069902327094209,383606354377963255383750116880430144176175013251572288868449192698727799462852,33270087324466273981323610783416409961087643027859321396577587685105114742437753297861,1229735796222249267491911031730676635350368872271473032586163135261661351899503125199233216958757684386759,22068687843956943137421666868927433,204715715834702797636837746145348459466,5486560503535783591158812091441884316251036619,3179183572912907672899575454672,1377628529330326676726787055228661432884178,47371563053654512606163,131516928048843310453039278801649394854921817979092171537326412241305776565599861533958811508550474710,30506011848043778176200983613021143,212690516020836410021160769756261555160,69453588510943374530898273249001529268700831934879266215538294954070974521676787074292831534002052058,25962742190887637160160638316092381,1110983392621605205558289099412015898976105715068279009532428943705835078588382902210722977701220674247646,30587131580520218016820611609304032,348932491296809660466281005539713424354,941986672533550431836393777442716497484773,1372155428026574984670759829056348108659687,30506011848043777960023798083984361,135618089919629541694127087330568347039689841744471240448263325978495041215373614167443380670359477226,37930559327922571189229,38133366589275865827139990013582318,47375868976515513850864,11539956792213669062204276339338155335183474565625540155981916422343769671523550645207898836826706149679119103066618594225493330400713718,68845141142178343740678374356377736982049338977046323162611709567612015824805580145321581898990554432953028549623,1137860329527747009201812551974395524821218846556412294427586457248535196965301857661417643227763515661305,136647973882,212686865157389938222717651478962510843,330047521977629370054974460,3564773477729068701219907671770125970850072182896788676099211169791843179605433341,44217970634167796698663536673528830,2416733410593332912086616513535]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5628440285193495658666843821907258279877509090932428186192836341974704267631297461025292344107069930131989968311010626415755860264654608219910240415684124965205699162071507279217195943497597943773678825624915588028384736764260322830732777010698343836160852770453836967953497087713444312550374668704677762090710928402265682246850510891927875588286919213351853774816031275539542705101362738163774703192229009855718830470909268312022036644335465541908477680539412120161658889639115659809185974395767459464445614123881566772003430241159661102045576442344421168058125645594075559929254975976280119123151363704500765935624648493850191392055478290813461548987900080192722894703877983147114695126166004838085306385509632456334686752863726654775110971577012854056621168909559386348452654615278558748251274057914674977698352797985258369539944177215213032259060875095123143397966320916817841137941393398609281664458593457423339068444680507761081441883726432564776314200488399560064751889028696826530509840979160382051578462151623601810922504894034528867541552815721033250610730456963831391915207817789661517451458950931287199671180514389830865349266791944078251773990805692660877052643823861489795263716907655243401839686905937640797213126418513721192641333340994178061679258207753689294718271375029612981510486564988930392144574555137734606357206840929429222590811385935584768832961383921996978102572369619227335564647592557033620883656953102448404700908229476835838806476974300425019607996681034275160263926292314481011715803595277620246473177219456024882343641320513254985834764030530278477812932716437366737930332471097141695408376051356097689152857451886716701514755264145289870643663037533679517276136778641526295582408090394073764358360660628633441779772073022835979336138197814048180675706621666254528013092183113449310052715802698350246904295167534219092146142666940747576882010580726348236193597737012131047561703584327150026103474683908854769950660285432554115155160518722544197544227962356901694799149802628349940879287746933095468863574413604548399587694732651541999224882704538514606429370404591917492801234876440075331344319756584969506639726741180677038160248471663698253698619477036376633403142915712657458467828848567910206551934332021785837876877046309496320144783807271277121411601738500769596244443039518821110545749781445051612117817305833099756637388240599722354299451504175370948855907496522453354775146891285297522532921567854167211363007618587617985868455032890047428819735604433015468578936668119833169681158338415338076492894932811578681366157159955825032947094750143031272794896409821984440800020646197294289844743920290064771303060745233811828082230037654468923812226748228705926379987824069698754134781283930960288292968688288012798385183713553879752491573441767429871269435665455376682062621605407663405239229239915796068086767546396025829994088403793387600301560163838423823892551520504344442910816518811717501686942277049340693273514576930842850641763078784404691128031918708011428447665969462407461701175421198610555471034803682906797439580886809346595017088680909934821839361595002162353095258589165142300)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [34400759436557670040780546606636032,40242836246231619833434049112185857,3723874771756449818464516480003,3723877189608053087095567916036,1075146929900704344999821152916002473116649291405567320274259167360790087280572695923227330347272677956613,1075146929900704344999821152915097847419482758628820671953878793080686415525372379016669067972210856631302,114988526297925576913199730438395927560,25962722379003040994113323095038985,1229689317044145828315423155602288055230379744265963063113111457566403629317107020115875057713613903240202,168167545084268393155125295984755383307,10794834846150292915297037800674564365531323404,435153012418099204281255502990019846065644632416192652821045982415703692975120,16554934467506281574849880506920066652550764295637733278043061309577866823814332762779066730880017,181448059778648693757498328056246410258,150108559209490457315186592215072306116526680291097287053565970930046585703344876224996570886126705683,568963797081648130125726095965698911845694457840038653036013881907669824922551437434758848085987730496533,11419359161535729140109969975728502133705284631,271179956122050645967460099145922780185,38944732321035051327637748905188378,131516928048831373541601950720168834658652269355900389921132587499573744552490309794216609225999916071,329669071140206931710287196826682006568,40323936174083364916466161992637482,10750222463390606581666017180932808565182438447,25151990502776707549752960349838386,136925250427841938644420574668698065972,84416120135595679671389576297267633205,25962742186043669560208717403036726,279013757435354942803508294134349172137899365214554660566813702618160077313790016323230776,150108559209490457315186592215072306116526680291097287053565954593834192879192894580995409104345472057,69453588515018442162208912068744495220634056211621487901903395640974602105675780120700647266871319610,8807603649198956252713191712213298851854672540841332263047740097313585018841455653825706165379041848088665147,69453655358316969601916759496229308037822105527872223720583480077711410444713667844420464181153733693,2249014053214797451757326577243469321550752324013867077855681204194641767901109290927432047678,30902459610254043575673522468051059744062473155434422606721463331446599393543349247040,38944762046103104174284890556079169,34400709911701510600104263862721602,7339764534965310485265852425948124956456767097041272911531033363447424014825964554907936039156560844393290820,1644403253825741499600943934173685129616453,47375057994317358603334,11196291815866810011968004041531986138970037319,41216362206317806371462094016388168,2221506862812938601570791544826171772116041,329669314647975300667681436734557002827,30506011840789780032247877854731340,18724296300863455877280511752587996945271175857371466745291380313460426691354071734927216698727501,38182514128554954197144275024069766407707055627714349565444483653943819903481390914104858646570033039637113740367,25962742118342347886217193354468433,289791906777763158809924318839562706003,30830500683885788242436133570354260,2177945404801116462586411520497713007828055,4753999269073784576075235335257,27098388731364037204315770187914330,69453655358316969601813001642199497738813712672617522575537166596561635573810552930124035123094592603,30506011840787713978870835596467292,281815158975264327168581900465689861213,10005052872147934813984145704727426662165357037036040363222,4660951429520917401659474896266904418295029483540148686424529973255551527473203701735812057368760460784016600,3307929331389984325761059298523,265863855385767855564563582384811285731,12163081962518817783158759987986129997195563074266295966950,8807603649198956252716673096322027495639465498113048647249475466406920392387019160711766875684554670349032680,25963197755239946611986586878254326,26611719851690145459447255248674039,279013757420510031689253997889123861894175780974685864406690443894047109269489439718415610,289791500535351403258168309819045747967,2236791837356790513527926054185877600771852756296644131206334912147387184931284186710368754944,7549614500735505621528542875798604100841877822919458419154093358882050,281816538654496022417107622021683223811,271180767418438420582623332003373391108,30506001937267399659799839384509711,1034939616672985752487077775895377082222090807045895061468762006430495725575129190776881880518,271182714648602610782129703237834251719,131243521716394573849903203633244304534988805239885592925069921335556627370128729810676165980820413896,85178064450114499509827381686190224109552315240145301561155017,4575714141275981034693186756043,2177973983284185192088931761632634967268812,2177973983284185192088931905767614252424653,135891429498400879806765327738807767241731078990291406216798461988381891208548932724043735235476856270,204715715834672573900997509266607873487,3723877190198438901274415635920,168166895938199380744525814365227359700,40891873363220765341770686139243990,204715715884220399208252957143729348055,30506011840787566422932642013617625,1075146929833914002445119222438960198151362832620639150372881805899803303687022647625248607036991360015834,84329412656446673457810335538000220353195650345114201541011908301806555502650686342742825296344923418375313956318,28796536026361086343758650901228543241970359468461716851617235725882508058565188780510364434242921872531885301448678552853748149038873366760316821412415200517266943]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 258646974360074946146159304377565431360162539021999696774676785630669077317299894131231036709906050139602548025620211513932744302133420191476022027626757344600759668175269242840531826858823351377946799584417802963547246527291434526755759675399966360163365850637928637045100936898947566282583382371576589002586411369806115518683707999032829483013494212802786736696697105468727415723350873972336108552589726200222876844864300523538805727432470559520381423303796901521008141426840187046897164194441142483847831236124325582104488293067736417810359394015216205008794472292172970673445797480045876408297179995520892230445542460078974253507356615729728875608929384965284210310540361488566326062236135736827122767210073925953817692172805013179110277367395658530985626976753581678054295019937619093453298146009031128946871892727810586806671230369440966895908946895595154317198018176470126207196292487217227747185217095099921756733686101616307265877933879805954878357369744496124001128159887814157592784221817960286516124780051412310864314671424738525143315037479811846449106206130655677189051393824223733199813480361091992924152231436246614119838456611832258829058493760781079471699436681511902158238404039891909377812547637957022252417404462263386816532252726887570237634793192146589673182476674491356794213228020496072615247463115485415605517105449171443345490686574145698526980045993091503247962376072799094088346092616568019011775597964968524271402684646488492819755187677461319340764880048163583337494965483398835548081605076559111667561175503053873808676467709612443669264630354366628348412092738298365834537497765251115231573776384978879459741782954224806875947787407363999382959592841015801795590599494810379810105573333139986407568469642003056874838254627860650462341538055924372584196031065489213056753487975570624958131137043715179332017715423516444734429673088575834813502518811663834413992641955928236366045785449693936217824224726155748199550477116192806770142503453833101276444133885787086869356524002700167143668934141502639882759615088080195714584983176895411581988876117571524884618681492933965631436960977812267813925191791248287107250828871866807313285728347558480827334469872628672934905018866437982003630868118303315910830415160277014649867799652286119567566678614273092646624084369846670028588448928309651281326305395359615609289675876008248693261440009924668148059222537211880863679476259453996765006477720429746249704937523802286543709815554643089936389345065035351371775326333646839770441581088078788873908893702462946207831707044712427084193578280181880282305497045705019503890343052050782941849268657876236562714404958493286642289615417437049415273335799862272803314761421495541764374552501752392638811387846504583003115672272634913647805436980046970248171036687757085661709134373785577800328157079466540272947188615247620781569928644843614935645736614399921220722494152790385066647766653811841499169809508131169201857791959501934199934621896692221632349055734927486768935854797361043398070114025185512773329530392474983297277092252093288148545631150559974703035441216217403201323310928401796152987200508418369061435603430392866826483782479708155254467136349330)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [666216527735201218793129701720057295085884102597137030878732493143438965932379590691322314261669004917943910503915059,1227449572301947650758430686502799624271077404959958903349795505925439576803514936522371658479753914556013,8478221253777267495146594629212079173200706220295877747663945354167171992187382039489723306155630,65538393181146735252481526578034766136033890290063199571374225452702759773144359560696683362253849529014119112303,8478221260740521350193210043284442881443474824472975868408376123322517492375678494311526154444400,38944762031595994302880543442181809,1034939117892732813243817557272740246847295136798970695072939490870042291260608310965785075510,1075146929833946595020740514930790803776485325802871649418971640005581333126243529523761808372767918726970,69453588510943372952316751291828536134647062660627722932853036505811080885643867685673253294231887675,568963797081648124157179362858702581802663450203022572289333690206700732266835448196974243594305070538556,1034939118499831702351679151985864351165961184933691272035733525418850903154861553466227629885,76360477402572386522163121597606264489792020100938481282703815311987873295997704474812518328479593908112468811584,25963197796344310138772298990526273,1075146929833914002445119229849653909339599339729182190928907908509082322288018746150533983543431656972098,4536101270715826118770638823235,69453588600582905108025832348902007632640163448156507786379645623433669893442825907924445825937776452,8807603649199423508030416548995842357711899134524242903116455628291258316936286420735127855849576841393807173,1034939117892732848525213652184387181210937133034236795859215702234194848307651451211720761158,271180767418438420582497224612979154759,30506001937267399695828636403507016,7339764534965310485278783194345196701477007832891595181016843097466109141970948917046039186000771640820506442,895967350459632627597507714153466394223267557725804108045096970303915587152600276275722436552431243894603,40242806535669791468534312994348876,60127351070435823495403791928258006238062286294891471505138314406315684909161980943572925429906103100302470684493,895967350459632627597507714153466394223267557725975747545673949856051722019641110904287735334115807338318,40888090232352581692427236532256144118098550498870575003127839126004472421391912939398856265986763897999037046607,4991221952191477257376371647003923842541326965194161987686503799561092824876942487581691632248545190699474768,4991221952191477257376371647003923842541326965194161987686503799427272014813855336880432837081571596079341393,895967350459632627595929251214370722223726452275325315383254961756712812842909802381911017259925043158866,669741501052793603087434263608826733371219,7339764534965310485278784712121968615725246160514021452772705722057252120797141120171422933816194026508394324,30830500683885788242436133569863509,1366734840804053956537292051786639048023894,109371014460404373486023890887874315692854540702818541552013526746773624683443062500777121279482797911,329669314529125802308349581039601459032,48103143317160295984433938993892626244496519928607585114073005600779246528662454926018986353625132152054893584217,460482531938762122030161655960670325908547441561801526204677328917434690084699,181244044937473800445988390233830422494896011616092,397747368002151592428150622,138898899244985975697796473818171366962988764808356763510263388037939367937897755274838168481003282271,2308641084900911383697794528023898035068768,69453588600582905108025860392409047736704891614853395671778761244497298846821655398940673129979649889,9321351819491236741638231991996234377697935179594345037717469413803968903950182837092908442713304196377550690,81961393128635881996087342879671699260567886218752391474061155,239227898507727101862814604655781795711739308517119557355198828817394878786786995754934118,10293790752360455773378928189012810278890084815933649224707274339253021600186757054970642234593746601002934119,24989711411647998040291584386441065,11285489353472046237727025467569829245357662062,26043871829302539998677888865181588,30506011840787566422932644429537257,10714344916158707364825774562563940792975778961534728551736719718218515207705260354213714726559723,208413782640628720298878341503819536921386746324707714895788469019845236801898207466182123088876956555198556062300315236373950158078892122101,3179250064128098358281342328829,47374517681123292323838,3061244655041603959727113023845048203405938773057163744580972552117580240636423676153367342333180246930948994951415732653150289076223]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 276559078859989324099474681999583980057133004038538287879367272510886803635077752971944919261085807387496568119487838690576566198950665078531450557336385152426477094588221129500153979444484242429503258391824472662570291602539510356881383404179428212755673953107521072590974592572293489868809314955870699913212531536583356711612441661509876044736852727448979820871018728172442187743939310534319405183461744606160485766991310170783546086501184055611914111557153896576099642264328501559941997800894658688708639186624964462980878025932250007683762280826665888094423472440727099839896388107256057566759016283301303431410199811700502211757312976574652769021178822406150382663690530370070781707115703081531338767382988696464962781462758961775543497807537234285747755978259641336960411747573245071957955240177259005295864277766530687675408974981798912795369855814765982120878149180372415370693080284435539364789172248799729551485433416256578279591383641089430745410138793997149908322428588278858538403456040793217234855515837262049451033636104543848483894556904644574460383144427275518711007058868151611416680897303747908178247406044970634326642903176448403107336973401750614316718676450293805852294393213907913116573248378719951252848148102367336489603957541959973035390359006295811423685210575635995934582600347810957146883365969012961161600020690325492896227671302180303150738864543278057991472712348787766804912212415076917056889635247027680063604731898101228972298942441202352861986049407994084277618315797311495294113211124702589340351690149860921039375737598124504511761013303478947860818280617690308097282183216014419872741147551524827050004494122366418712527838686453797877904183261036858593994385452708564462773731845090209505462489568575738208823237752806036417462624345221630359480863943717946962914701000657270368768782417851822604064615385570447636538064050221091865422294850787040105990498201783883805074616681626250468914459906944274545082245411447559914009731615451042448987953657868145990252743416019703801176228889109816876526524126966362099631782056661234824255905414813734512540359852144244877703329173213422214755911608355064856571112237021014109268541582033682563279086976895210564032167162502452895816793413458024766349744638779051580515773578888234803555445868032457197428282570968211873042419392903780455366888016896726720856575144491618388793307310927531976926097061218826068834025005755313722653630487340051231552187955847583474533321453036426529589534918421033443690152650644931862049847771710354339291748674136840185291119388168769002745624029191932395601284622140677697797550879063887929757365036203230266321645554828209997325352669147673763714202387047813597147391544002082861631282992158992872402025412249973831240327165417991740919747716918342564776961566062323865095605894147238700531624437791630754176164590100034378805715497781394848495877393190005414952065822917765207997587117301128354015738648916366422729473781607593890531947638590067382384618630090144958076534178873088277762052514139376)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [8578357880238647214931388934122958507291004248636697771445506207376676413792256933275074009047218,1256584572275301336740377829735716220275715086841538154044577813425048323070714757253779468689988891451804,10714344916158707364825774562563932565050718394035302411223096564577261189512213298647969464164765,1110982845708758872300775971889689737327509710840387342401299384516920327300973526860220463621577793675680,38483182632078228504776863429419370843912369347543902037372877205461623651557938618528712082373801338248320098732,42269215117471162128214846781694381,5659434593892025078705513553039248320969543148775769139320498489301126129751802653957847866463882938739282365256491442617,719027515827586094961891288813762441813182851674983125428654291744932775233851732866085290716736184754621,689609666462924368436621497509103896442095417084798951732168189672715351780664842433724321073172866393994781106741702,5890273409659585289928808630840442874929682903280054780618672097533753384394433707997130193459669879396344308,82524282461751063880414719057421045525916650155383687732551347888415731326032867186770815086693803186021390721535]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 365873888910710541022003417945018338875305118442429895371215949925890411967235660737597303806870285077721168887628521107125018197520837600371494963081676739801943183346882857994500355816853063986333294415934113133174053439978066697316008719085503557290834371210302527798438796256888408906928281425908640545324570510201254956433777464765953517636546750082982678178564469141275583606829859651581652833457850013959679038341430288837524408576610313868776729734101353183459750170082814800824944022891164806197063513225280829360587463157885523437280105715645163611301009214317392099846431463691294390368985450647948131756758632868641507696302589569735365887512436696478989887484993041982486640151318239946232495233518121489812595929763450339431349196754243029426932990792864722514800115383632398230313472523860266320448501436993932736681210357585509217367956916470025411409426313726748755411743577074962443081086584766309473606316344427579006958869252645718870011688818466265544234676495652100529206712698207483893701139866699326700118865470352119284039796125564356575904364566303827729928786822533514765398646389652239257147416585244123568891558568608573399525252788475012600188503182907338303701847691715951291750314298605935569173406666768830759582105427567981842341232991167226642115954178496014640643384224516340196923975588108566112585477908042038665289261296323421558852676857782248965254073736756961488065721339370945563024416820172919720234779119365913978355012166644705209441497793267023828909745388595471509917873688396317670279879373271199415906442655735405967864605694133212316349287761658959011514621213647219751046433326949732716333865547543066244785331775382679784328180294298504697782973312792696462145626179464218478598853380686811505244503683393479568940355211833929235539673666899240685006717452635439523985939021574517018894231680272545578258488478977831885347963210730024380972335805266796289781938567469938919400370742540866002225322461426356490964836228922286349148732039613105321191699461224380790669941043409205251700712400628155513138208616467560319896791964009641846443056762600481842695277122451750315895953641549971103782969470361304175685721582248762514356630024540835314980169674648773854291710569344774649073766698506327154434951824164110845390684116354281083986129199130669929600022212463596025219162905844167556722194152533692392285412074004732676666643843088303257712854293888189371066246510152972968659353430535187958872092430894081298603595250020231418045278503249976337722088608275883057873771459382764871135750212576092558793170855442115196517281073738488617293302525079335357627575569566999123851615892971635634704552166419381107377294195574641406047616415432611723969766406205242703478807317915260343712754632160668838555112)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1307903432148279707620333808906730049444667772709387452360704220256478240643405184712279433946,126335402425901581114145236315353647732188819219464160166018862196659834003433110475711209,568963797081648111225378826582659367826302527823815209756869808614783858679255609774935358151476574790441,10981343295648821125125152275835126579376056459329883605982269173318847222745500002802820949582720,10981343295648821125125152275835126579376056459329883605982269173318847213073355341915867068867476,689600648206190428340691351823630655000357602390863492519372040683200187708102276032378731928141347859833267129787298,1238668801588603683580922799089782136527095239327600567937649497608088410045819139833531351638050506646451,10981343295648821125147768912169706767436285795887377097722029840853212577632178300512375771603931,10981343295649124681999849867262508537557752721595438916051055866449006074689819480070932463199202,14185629406420063147389441646472103291133606210041655342861944059411874014853505771068243822355434,2418038768986676322546724007894943237633225099261812018900876629674187458817255853019488772468459358022604177193279497962474874971135]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1883219296404503976983206246620653342295777146517888780370776403044044799132090493792907375540211468283897773661639411394494924471126964983335546430181266013294968462304754112920167510471122183792169251165011544401763180339388392277541536771405857780163907147772362277099386099043642000942888737741880326840647076870246226011818025829910562698549898439174350440246522379774080491632089721436326353439839233079310684455690076276841512031957798990765156434766431393065942965233344744375675102155397622205460751563850584115538734483867604286098904437258905771941734325438563941880323895996334239727386205723133757280867253199800799062332892181540745987687187736316980888010642775539714254593763414685175152255260776430590782873360914459486790856331486946604504034231641481063709030671196958258395495655349057122889829493053295106081280551120132284446703720412232312441018666075166801985265017033050975316438591609836440701077028347468322601314118936423294129533684676969958212408820436195158244287129120065478158817293721860876747028696597154808926472821173835747556126881139521535337975022322732063953055413295093547069900755193826328974517297709576268616271189486641269220011161875408161068195578949447011632855903349006685871141369051056161976829246212606528707231194167029804052161881968790640242154349886079096195494814489560264816024715975211207603895886217637777699842713894509277368107718432046865049645205351163815856955711035602668504654475359893392181345467632089966349016698113567311095162274772039882938825150960249641357163741365866505282394422556369468161765170032105660615020707994020661952359105481514249529241378773414494294795123534981054381960957932050259475521618170776135933951301069764625574021544530767362595343121063732694129006980504943674162753214012613420359962942848681648068832202563814306193808175121264778967500267346735737526355119555037355064103686149673316472926267653982341055560828222598212317262956255955116065131902234437206635851959336611666268969644382913187616472428985721048320315192159907634638124304549328135740190102672994062292379941287913762969736226295175335337245676655583811602054430375268497290307473334753263199086191690362504925975015981831675786431375976883593357697189689411558722698236968846833127628755479259652945881251018306666161998462277469716916875544732256508015177844482436973247370843444133643864541767075721842115575412240427126779892077446154329871294790080301543988398116372081015677536197344691552459448881356703316344351503621555129433984112171761539822443917744947286017586003590542923371238080347121866034786385909925170737224881907392410013330671936376163714282200886102451378879285935748635826723843214188445849933772809013927187475898909865892045755649259751000000073961965277500906670585304776236423789095484496753186246923238912097560409410072)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [8478221253777267257976352364148406880999162225615157065051395695306343460548758975056329761694764,312791155392479034898135253736719256875243502813602208933415963234520153664427067166064953399942642142565465619768494,8578357880239132882154445366390688372767710128363358373155269242256989366894691659346375311172786,8807608129509460633406830324155400156723294042456247388790297087872017101962373217498047828328164661276517555,69453588600582906079375138748204325667843383072473805609678760572665323868727789538294329355033715892,69453588584278660125567387072479956009394789026303153338639398054865498874977484957865551642462069941,69453588584285622650877124085470131360868844518064559724750560922909665370653989190823727109719532726,76360514105272211220663076940061283386328685043475571686664961113493649100485832736354977185738508191761787593911,8478221253777267257980875603062181093531916066173152732884321293300088599807735169532026449110200,8478221253777267257976351480670934852418008299904566803787907832011060941063811166332661711578297,69453588600582905229457498399447857140578798837184283953625768487354283321059860277523704577754997946,8478221261734560724128199588391743786157775437729055990003370200703450015284169357482236473582779,8478221257755974832849906451148685800983208716925406783624588461179738200138893381381969469318332,1034939118864082119644003352783263458695370979929142554358009685653565729980906106942204224701,568963797081648111225378826582659367826302527823815209756869808614780535365867328721118770504259665503422,1110982845708791469352974258647139727485143851501234107885016793580620666867177053436793839147375347180735,4660951425692861327158303347365145541233083794490256082290048563689940590664537971819632018044031538529674432,4660951425692861327158303347365145541233083794490256082290048563689940590665268188086592565067226659522979009,1137859782614892520340727591473490099039762984393605218330493091864171630121842528322693331819793769637058,84176427118043977244688262587388879494877104219692268453976854427723379930653505951231497486581302699508894344387,38182514079275919992080821021615272273781311962584631475895571762908306978299174143970533678891127061558285411524,9247955383469784257010539413009712727476520974088981239014311555767707685561836064529990046029839714723898565,1137860329527738857576644559138928313413779781098333472677052603029832978954610449366916035873472822977734,38182514079275919992080821021615272273781311962584631475895571762908306978299174143970533678891127061558285411527,75759250501384473100697874334213202846428278536888009338091591986421063667056697153344928094604074252225175168200,1034939117892732817767939948522272771824894240101511272334376025423420025326730699109795701961,38182514079275919992080821021615272273781311962584631877605526984426428950631067634880389398872593319334607168714,69453588510943372952316751291828536111609195291020010746359601705448010720726380386933439186851701963,568963797081648111225378826582659367826304174132111311227022858354661174450224839856441180787127301022925,568963797081648111225378826582659367826302528225819478956233134499988094014429206490024798761565743588559,40888090232352581692427236532256144118098550498870575003127839126369847830724639804873660047926181567408273204432,1034939118378414896587571085053397981989491253268540844594974805340612627546180035640902100177,4660951425692861327158303347365145541233070307932694198328277472172320258671995105323323131549821580725036242,75759287204082110081181060800793585527266952433622344861023896513041358366796212234570393965135758635350694110419,568963797081648111225378826582659367826302527823815209756869808614779205732203538645774112363602094695636,9101171472046152681887956761913024507082366455874895576936653834410500195419373416892989625859154149911373013,641552095899126890594910202451484827536228286309228138193406077925267967124572911026124227368796983048216764185945302,4660951431708168146813841534176958141603580980139913542899417700999493236127654598226611319987701389218882775,568963797081648111225378826582659367826302528225819505899382219955134120573078902934835295311671857358040,8807608129509460633406829777720466051911152382340582581582098318924428447174983377588937813899321913817769177,568963797081648111225378826582659367826302527824035928034177857171030103824269745965598250663957659493596,9321351819491236688675296607299590706853736340205203349890412802447513358140782208422829114409699077100479709,69453588510943373802301091504034505611401332907136506343056469655652415693316289230149053506669094110,568963797081648111225378826582659367826302527823815209756869808614780535365847515634680424634213969536223,38182514079275919992080821021615272273781311962599443025682097659660404804666358290300342991460139187629893723361,8807608129509460633406829959897572170687905008550031316339946066318125500667611986684695716907104745002968290,4660951429520617020328436005507120632357217985456171496054823972995256557022511328082967637271446492950373603,10293790752360522592238494164883902584920146336900246083238331016933974865850504470118841639190647337747293412,666216527735196736569114684812164871600620669108610299847226660921589157523886770520853216411552149308097366639879397,4559597732152553759427982860517727371744476577897083921561982271659878253922010342051639789150364734766850297902101800223,1633829188361797481423285119052230555212902715695937252462486692153179248605539057701623014707,976598161178033579177879178275578105813396178361377075763053954183038310041117846927923534502442337641781,2308641085631078129429254663285999081366838,135892063631783834130001605065777568687382379403848012013233385388349153630107257370258813073947206980,5009574421429902267221789421666824988841599943452517794313244673324797371605159202909369617040749183751005510,9112354639218024803029508282936768479098690002267812432278607766474404953015294860661168674022870,3307908780684068545184770794967,8478221253777267206096067748170276814586681813184039082583218429579795035904259737174384369051100,74648409204474059186647471500938017700408518481900242286575614093103688609600486325517313699938936300,74648409204474059186417731853818007380776468498583909776043793669953863255647179494598592292305610237,1588413124425491691646686271441626788302691687728035428525010923202995305248509370870741098760019963661139022149227811721760166463080723879405055]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 4147445633627452906199090927252267804282544166201493206102226579018184729533413841796254038407098009006059943243359211807295205516922937333436966507981018869796829824451788607188077922406904674425767768194811922740565052276988468745400764846081098265183359959076367707146635315685193864114860822108670450428212870027814435931194387122901738232621023197732358781912641741579425275091730324154998612577996010908050619625795399952057556938795781296354891284151606805390544275593525421722223057457706323423901397075329797213841718674692563734970471588283161235063892672912402700788676157148102418708438196839144051652110795335213490472285886667780514200746948959637143757797699685663959308880754014919399801865874169203441541737045662994772301228563551055614053533671276154283074948739575901158352718426214449303756409735077606339305699356830914502316242955530472859382425077858787973461088798049652737069319937949385867349490820783537869513052902790312848975843353808981399335717519195676246218848965328697065679199396093398976017272232948498499954689988207554259809846473645938089451033220607213393804228951728152078663411541648558220169773742444678862159216940611898103256584830562951163580506541282816639652217838733684108702061047597992710078332568150219795483565638973021511587402263451004585379141669884254743074471099194036852078059685860218360025752685657328491249478817994052375386353939392206805068725105105995627732089214536575987689188832653419729521923082731163010217989964751879201903896381013160547120998225475917679903817761456762884811751769324055394665736319428112438143596012861794494405187789504083404515886205420636960721729172657470285657892067556641584937929291896195880279336173307188988696029099002253265911999239410894312770499379591281779316406399000713659426768697364992557493082249949727406163570445041608549844619148811655236976742702760476629337934448074795662658386477873580069650357693704172010083007239809700113600950013412237129422525777319865571444915002663701287413372109653423812796938569286812139169010102132498308836780587833489807726457453280156787272402500801909062168279223338204972584628336972521715915765499442794198488903204724585931030121390097698788487603765580791065684541712606830766300339435054780922719635306646746715677854885071383168656252819185627998809935508418446871703670905719009683816721231839078241764517232357987836984195616868344362195003474832638153951475530633611741459901265352707946819416939072937802264077177429124289488514136220588885100066316351485480390975839208080382778321434153860951476152167487846101745906319871176029864743626252340375964573249735830998805675599536279218231744322971357457383003592904879045814854730533355149787896398139932016890636147968681635847070503105255117468923911324780667496063464390165413910942667120292395690832215610244141012410648831051949634067309398024453392331531972454137165274324404421705307826004027942301288945029390376416870928205176336963792275850238042543092543669062712223982521030198955846422119494507895083607781981010150590264908831475564256900227857504584342996899948657138582645744602424)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [69453588510943372952316751291828536111609195290993067597274146559421289732515269785560768708465501822,8478221253777267383958144570870952181851851385475710426442989971070811742445971563391004109285049,568963797081648111225378826582659368001548763982262433510485055148646508399545221331260626868501227874069,8478221264719350075083031396661365799356394485139955330980650644799070325706752828297683881010966,4660951425692861327158303347365145541233083794490256082290048563689940590664537942103025265415119293640714007,38483182627596004589929172087745329347647158325688649564783708100860754806184447019361058806208002271573054695192,573444107586085860275020115347424446143914767900241627626570004808494464763037680383345096337759423014683,4697654129345215391817396500932523404652447570620956242628737598635955109392236969967951098086076868601161502,4660951429520783902469729110782165005079173981438590532823611172374307637376601875710010312093087028146710303,69453588567983864284600727741375379173544211657882116033247430463670860977657092427914959590267135777,9321351819491236721267872228703242942243707551440469032641737030799248294044745128125008885518546696852285219,1128901350559027643221152403726210428316771633169387613937524604622551049536691850920025153371046580660005,51971345109284359859958163121297922518246295798268875141637810932624386494928692715681730813609429986638850790126888515196044587740650618290106844423985,40891873363221060489695656701372211,1818553383728349419506006131620399416649528,8478221253777267206099686250958942945693325115490323215260084851665040799987763134264113228785522,31072192918286208363673242910435186792302364267565769400441098285848380844926768253263900601014215004968621015151385816180597,45284896247276553241139422033139768223680999752063522681422701249309983869285342299214445841655444517176319856832428007073655,312791155392479034898135253736719256875243502482277916390074076042770130088280650156817814701948701355995107926026105,4697654129345048485236644183321629270169591032351297464403842352653602482948128851993701113700303578371041149,3723877189607836872532012279678,581529036347038422503892865,591068576128544783641595681888416290828203439851712318826411458369185045621703580032158849750118995582682660478723975,4660951429520617020331917146745176137296760899119996602484327597983893981029273914797631240687601421991913471]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 36404569121904160428716473786870008144069348650951977969464002699698888409553917404942478124355959685550198889995395834138249722718184473968585164865613455671288273744895637008594060788872010390433257369136537788094947546305316983790041826623487205666470268529691168886891454244413058334417519282365151403936887254400413158428059706296762927652358972885007971179113549860415865033354176407280533749879269195087679069984210062036262896302860367598315571611555337040574830637716984975139832179610270278534355963901673608789618862754700638006852450407964800380983859021418066689774346208450519032850282054177777562037041106633691377394119806711073292777827601881498546790467373205574405272213853352075104296482576017112454461222490524476517631908685212967493119555326676910324513779984819706545230379635410707738922952792420923683599504848424285258807134687414828775638078730470216188611796924014069500377766144355662831070283551845592930268326460814757976392759318734683734892889297980432949279245311870381157296588954386367400021003579239684735687113214608124784658047857176234241488102207708238013120249741122449173359127065848777581894520984479506220905325032465013029954895190725113115271243269487759258670858595558392802667057193821728851221245695249203200394242736616307555833259285588235303573890332849067548082012025157166488840786017221211884711092317336106810238537781819840537244091938364636795354988785715717254048856315226122161937664466814439978253006623062028413791011486889809129019662668318104771087876643811817436446923817901484521795449385694280769971973295403931315228021787435017367710571862324905318348204202214636757999192579780896790398836134051815296260357561219108660333380176887798336630474371615279675199660381229588755534047552269607198322286684732221158297138270949530756572879010503816735563057935070576155727399204502749648919745040143263652761523166109811734739350005505091859159015955591176457721217396655620266116190004516714119049560593380172590221536104025956178590075625327921746696901996463764577147349654590764628979833938307511066280832647472054293070039655693086864874095293787757207722898313419954358875537476062849808392195196326739155278098688587274518450300321337449777259303657993888724493125047644063725470553848677262578765658508166718856312469286591547011172494341934951813010306946502879940460006417051016410777732002705711524602150947568990121144033066452967090819788520371659757231052380865659913881571360281941708850164712993627013935961768633734055307079037067631398897759250601688515224667688682656361257524109971916937950401973396906839387547059998097868040349464239926254573011864301566761327043210036055866189261809211656126705989526152029994380595715910946858835898598709031461543462260548019070641361973191047580336543652801881128104963025837814352150996672807823214007575335592864108659033979662995360930743110430086646227691034028498499525481102577)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [126335341539640235991676947909270049625063975856379452302051770965446195343019342538320352]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 481 s12 10240 (Replay.Compact.unpack 481 10240 59868183277255469424403333068873417052188838709459878651219104128657262580974327735782946022433825465347338816890260710116622912742163796010347936689283575797446180081350745537632832197044539428617750659252805630225283392001840864547324800156837848231026447630603773122649828958316821931478495682803175420902910732509526099928114352786798050303774018766865702809190753414522946017822755729100680623043889854078317760301565885300516159620474161589725128322157590575411423169538020348093514223203961589871249295727586320045924810362014682788452696026455159766901279217730911204790242001698522440710362753611861272541412481062099103019452593751020766463522771277078397484636079946864137277864929514023981185493205051896871125494359272122147227961532617195006556688984932637647879440975750428105971308981672031107276658029666723531900778964335614854677457370585603575580446349599506707260243152676890637660073770828654659558562458137885899031802643589557943381012086226667266944200901276780609155610458640447141427976724470157964744023357753755211814745766974588033505605907288581533303907327565996105220893531283411807843321814772847935126861305466623674283096339608558528149612696734085297342578805140612907767071705989297815892513251894195439461981319479080510974747289502532771718904188351702208676275042652237835393583057849696544635042014994600814551114159127552499980519546248674882196907543498265186620062530065722369796864297100823728431146602418260069033113865392278995168743998961232454999032543426669067687591608609854934463378410216427645398629306843461995904849889450662600905708199507913280593304198563876106459584099105213610483368385944022236281994935945577301649344943575594110812372837936992827832756337079132707059643600778438376514679182934070422576129181640669037162913255823295818056791443425297043737978420424610533110465908526109261013214294641188633903518782459883901159229145751674583594964978465171253924200685608362354409500156977856824662174276699339369225245295250176951540183657613180280184360881618015832072424895614854660645169595813756139843691582734113077728033862750258718959828769610034533770148468140180793103624036192986628790535328682024902190528011200888459182668387330701424030101781653299504531379445168338211542198772839206920941864854268922795158328426582479186353820093846900259172561113185839036452720087825666451016526926784454234701428870583614576160052457686325418900450533967341192065752814823314346485041469723461225989681000881359253943681555686611628428649290826482390378761765546217846708910285723898798584718005796093377003626666416171058675484501324911296065597241709751008251933197193080375913981916036435219642230970023192)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634391880183494429748152200887531509685946176227424573063176 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))) 10720
  rw [show get s13 10720 = 32566525367594646634391880183494429748152200887531509685946176227424573063176 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634391880183494429748152200887531509685946176227424573063176)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634391880183494429748152200887531509685946176227424573063176 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634391880183494429748152200887531509685946176227424573063176 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=73 ∨ z.val=76 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=182 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b38,b49,b56,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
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
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b36 b38 b49 b56 b61 b63 b65 b76 b77 b84 b86 b91 b112 b113 b125 b127

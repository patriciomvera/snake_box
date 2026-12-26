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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72022507954179) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 11545476112387)))) (.fork (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4227333) (leaf 4243717))) (.fork (leaf 4276485) (.fork (leaf 4342021) (leaf 4374789))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 40133315338247))) (.fork (leaf 40133852209159) (.fork (leaf 40133315338245) (leaf 40133852209157))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133852274697) (leaf 653673445696395303623195672580)) (.fork (leaf 18143619719177) (.fork (leaf 44535120011273) (leaf 4227337)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 41233498071043))) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 18143082831881)))) (.fork (.fork (leaf 44532435656719) (.fork (leaf 79716807745551) (leaf 79716807745549))) (.fork (leaf 79716807745545) (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801122309)))) (.fork (.fork (leaf 683387635040034771392100712452) (.fork (leaf 683387633859443150674689409028) (leaf 64327134912533))) (.fork (leaf 4227349) (.fork (leaf 4325653) (leaf 47830433718279))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832446984199)) (.fork (leaf 688339999733882083300511727622) (.fork (leaf 65426780774423) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (leaf 4325655)) (.fork (leaf 84114854322199) (.fork (leaf 18143619751945) (leaf 84114854322197))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31337759285257) (leaf 84114854322185)) (.fork (leaf 84116465000473) (.fork (leaf 84118612484121) (leaf 693273020434023940974270644232)))) (.fork (.fork (leaf 35737953378329) (.fork (leaf 4276505) (leaf 85216110829595))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 18143888236565) (leaf 51129505521691)))) (.fork (.fork (leaf 18144022454295) (.fork (leaf 34636831121435) (leaf 34636696870927))) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 53330676293649) (.fork (leaf 713101823203087120943374598160) (leaf 4227361)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 29140078338053))) (.fork (leaf 55528894341157) (.fork (leaf 727958917284696616160911966214) (leaf 727958917284660587363893002246))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 727958915513773156287776047110) (leaf 34638307647527)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4358439)))) (.fork (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 95111044505643))) (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253)))) (.fork (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61026049777679) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662))) (.fork (leaf 4210991) (.fork (leaf 4292911) (leaf 4358447))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605713) (.fork (leaf 32439284441139) (leaf 63225610018867)))) (.fork (.fork (leaf 757673105447744465411428859922) (.fork (leaf 31339772813363) (leaf 4358451))) (.fork (leaf 99513654485043) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4243765)))) (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738356228151) (leaf 66528439902263)) (.fork (leaf 4210999) (.fork (leaf 4374839) (leaf 35737953558581)))) (.fork (.fork (leaf 66524279136309) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (leaf 66524279136281) (.fork (leaf 35737953542169) (leaf 66524816023605))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524816023577) (leaf 70926620696633)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 69823350956091))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 69823216705591)))) (.fork (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 69823216607263))) (.fork (leaf 70927023349823) (.fork (leaf 70922862583841) (leaf 70922862534689))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4374849))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 46734143692805) (.fork (leaf 46734412128261) (leaf 44535388905541))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48933972287557) (leaf 51132995575877)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 47834057990151))) (.fork (leaf 56630151012359) (.fork (leaf 44535523123271) (leaf 48934106505287))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 51, 3] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 57729796874309) (.fork (leaf 48933166948361) (leaf 57729259970569)))) (.fork (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66527500640329) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4391243)))) (.fork (.fork (leaf 59928551710789) (.fork (leaf 59929625468997) (leaf 822053845287203943693542785036))) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 54] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245))) (.fork (leaf 43435743043599) (.fork (leaf 52232104534031) (leaf 61028197556239))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 52232104501263) (leaf 61028197523471)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))) (.fork (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))) (.fork (leaf 69826438225999) (.fork (leaf 4211023) (leaf 44535523156041))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535523155985) (leaf 44535523123217)) (.fork (leaf 44535388905489) (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522)))) (.fork (.fork (leaf 836910939368709852820780105746) (.fork (leaf 4211027) (leaf 4325715))) (.fork (leaf 4391251) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 66528305946709) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4391253) (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654))) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 846786653651262990050518417430) (leaf 4211031))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (leaf 66526426767385) (.fork (leaf 52233044189211) (leaf 51133398278171))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909840411) (.fork (leaf 67626072629275) (leaf 51133398294605)))) (.fork (.fork (leaf 68725718605901) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (leaf 68725718491165) (.fork (leaf 861672762837928402911926845468) (leaf 4227421))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243805) (leaf 4342109)) (.fork (leaf 4391261) (.fork (leaf 69825364451407) (leaf 69825364418639)))) (.fork (.fork (leaf 69825364353055) (leaf 4366867)) (.fork (leaf 124802288115811) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 881482221023039860632889884708))) (.fork (leaf 4358501) (.fork (leaf 4391269) (leaf 61029942616163))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 56631493189671)))) (.fork (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4211047) (leaf 66527500755017))) (.fork (leaf 66527500738633) (.fork (leaf 891386950410734484999266664488) (leaf 4276585))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 59930564993069) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 69826438324303) (.fork (leaf 69826438324271) (leaf 69826438291535))) (.fork (leaf 69826438291503) (.fork (leaf 69826438094895) (leaf 4334095))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 64329148555347) (.fork (leaf 67627952005219) (leaf 65428660183123)))) (.fork (.fork (leaf 68727597867123) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (leaf 64329148440629) (.fork (leaf 68727597867109) (leaf 68727597867093))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461)))) (.fork (.fork (leaf 64328208916533) (.fork (leaf 921101138278638931019851006004) (leaf 921101138278652443468940214356))) (.fork (leaf 4227445) (.fork (leaf 4325749) (leaf 4391285))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377399)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975260727))) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 70927023808631))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528306077753) (leaf 66528305946681)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))) (.fork (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 44, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 69827377979507) (leaf 69827377979499)))) (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (.fork (leaf 137997098901611) (leaf 137997098901563))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 137997233119347) (.fork (leaf 69827243630683) (leaf 69827243630651)))) (.fork (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291))) (.fork (leaf 70927023841403) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 70927023825015)))) (.fork (.fork (leaf 70927023825007) (.fork (leaf 70927023792239) (leaf 945862961526514563876414799934))) (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 4391295))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841345)) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 74225961426947)))) (.fork (.fork (leaf 76424984682499) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 69, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 81922811273347)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4424069))) (.fork (leaf 4473221) (.fork (leaf 78624276406403) (leaf 83022322917507))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 965653078595662189055595044870)))) (.fork (.fork (leaf 4407687) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 92919001325703) (.fork (leaf 84122371432581) (leaf 92918464454789))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 110512261243017) (.fork (leaf 88520954880137) (leaf 101716168220809)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95118293049477) (leaf 980510172086854270676569718796)) (.fork (leaf 4424077) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 131405532487823))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 78, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 88520417943569) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 123709085196433))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 86321931657349))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 119311307055253))) (.fork (leaf 134704470073493) (.fork (leaf 4571541) (leaf 87421443301511))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118208171548823) (leaf 118207768879239)) (.fork (leaf 119311441272983) (.fork (leaf 101715094462613) (leaf 119307280490633)))) (.fork (.fork (leaf 119307280490521) (.fork (leaf 119309428006937) (leaf 1010224360840251973481186525208))) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 108, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 1010224360840251973481320841352) (.fork (leaf 123709622067353) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4571545) (leaf 87421711769627))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 86322065793051) (leaf 102814874558491)) (.fork (leaf 120407060602907) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547))) (.fork (leaf 121506572230805) (.fork (leaf 1020129090227928585098253926428) (leaf 4440477))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 122606352326811) (leaf 87421577519247)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 88521357598865)))) (.fork (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 88521223381137))) (.fork (leaf 123705863938201) (.fork (leaf 123705863938193) (leaf 123705863905425))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 4407719))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456871) (leaf 4555175)) (.fork (leaf 4571559) (.fork (leaf 128105521160359) (leaf 128104447402121)))) (.fork (.fork (leaf 128104984289417) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [88, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 136904835539113) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))) (.fork (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424109) (leaf 96218744414351))) (.fork (leaf 131403384938639) (.fork (leaf 96218475782191) (leaf 131403384938543))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))) (.fork (leaf 97318524526761) (.fork (leaf 97318524526737) (leaf 132503030849709))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (.fork (leaf 102816485367859) (leaf 133602810945587)))) (.fork (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 121, 25] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4522421) (.fork (leaf 4571573) (leaf 106115288703129))) (.fork (leaf 101716973658265) (.fork (leaf 136901614280873) (leaf 136901614280857))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288604825) (leaf 136901614182553)) (.fork (leaf 138001528610971) (.fork (leaf 103916399665325) (leaf 139100906021037)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 139100905971885) (leaf 139100905906333))) (.fork (leaf 1104319288916514748262704726078) (.fork (leaf 4407743) (leaf 4489663))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 1119166711812874212685653246020)))) (.fork (.fork (leaf 1119161876109595754168954421316) (leaf 1119166712108040133912984830020)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587973) (leaf 1124119076801860423673539772486)) (.fork (leaf 4407751) (.fork (leaf 4587975) (leaf 1134023806189555049689116655690)))) (.fork (.fork (leaf 4407755) (.fork (leaf 131406606491791) (leaf 1143928535577249675704961974350))) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123710025113807) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 132506252353743) (leaf 123709085573265)))) (.fork (.fork (leaf 132505178595473) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (leaf 132506252353681) (.fork (leaf 1148880899717676649354309533776) (leaf 141303419248849))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489681) (leaf 4587985)) (.fork (leaf 133605092925651) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660)))) (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621))) (.fork (leaf 136905641107669) (.fork (leaf 4440533) (leaf 4473301))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135804653068499) (leaf 122609976631447)) (.fork (leaf 122609976631383) (.fork (leaf 122609976139863) (leaf 1163730740281207899548793618518)))) (.fork (.fork (leaf 123710025179351) (.fork (leaf 4407767) (leaf 123709622509781))) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136904298930391))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026649)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 122610379350171))) (.fork (leaf 138003542139035) (.fork (leaf 123709890978005) (leaf 139103322218715))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 1178595087880760525202285363292)))) (.fork (.fork (leaf 141304224555229) (.fork (leaf 4440541) (leaf 123710025195735))) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025162911))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4407775) (.fork (leaf 123710025212065) (leaf 123710025113761)))) (.fork (.fork (leaf 123709890961617) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 129208120270947) (.fork (leaf 133606166782051) (leaf 127008828317795))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 1198399711211152762293703704676))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588005) (leaf 131407277777123)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (leaf 136904835915945) (.fork (leaf 132506789388457) (leaf 136904835899561))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 1208304440598833875863278780520) (.fork (leaf 4424169) (leaf 138004750229731)))) (.fork (.fork (leaf 131407411962059) (.fork (leaf 138004481728683) (leaf 132507057873069))) (.fork (leaf 139104127639725) (.fork (leaf 132507057823917) (leaf 139104396091565))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104127590573) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507192058031)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902752075886))) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4588015))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507192107241) (leaf 141303419363565)) (.fork (leaf 141303419363561) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 135805995344051) (.fork (leaf 138005018599603) (leaf 139104933028083))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576181) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 139104664461493) (leaf 139104664330421))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304224751861) (leaf 136905775538391)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4522487) (leaf 4555255)) (.fork (leaf 4588023) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))) (.fork (leaf 4588025) (.fork (leaf 139105067229403) (leaf 139105067229371))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163835)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555)))) (.fork (.fork (leaf 138005018271867) (.fork (leaf 141304224768237) (leaf 141304224768189))) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4424189) (leaf 4440573))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 94] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4588029)))) (.fork (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751841))) (.fork (leaf 141304224686305) (.fork (leaf 141303956250849) (leaf 1089541))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1138699) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 4 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1531963) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (leaf 1581121) (.fork (leaf 1597507) (leaf 1613893))) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 28 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297))) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1990771) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701))) (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 96216998600721))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99515533533201) (leaf 137998441078801)) (.fork (leaf 96217535471641) (.fork (leaf 98416558759961) (leaf 99516070404121)))) (.fork (.fork (leaf 117108256710681) (leaf 137998977949721)) (.fork (leaf 138000722780211) (.fork (leaf 9664815120) (leaf 1138723))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 22 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 24 (by decide)),(uniqueC h sub rfl (by decide) 11 25 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 11 41 (by decide)),(uniqueC h sub rfl (by decide) 11 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 1 16 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14228217940))))) :=
  ⟨⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 0 25 0 (by decide)),⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 26 0 (by decide)),⟨(jointC h 4 0 32 1 (by decide)),(jointC h 4 1 32 0 (by decide))⟩⟩,⟨(jointC h 4 1 38 0 (by decide)),⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 10939924496))) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))))) :=
  ⟨⟨⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 4 0 59 0 (by decide)),⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩,⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087408144) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056)))) (.fork (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 12080799796))) (.fork (leaf 12215017526) (.fork (leaf 14228283476) (leaf 14362501206))))) :=
  ⟨⟨⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 59 0 (by decide)),⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩,⟨(jointC h 8 1 26 0 (by decide)),⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16107331696) (leaf 16644202616)) (.fork (leaf 16912638076) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13825064995) (leaf 13825761358))))) :=
  ⟨⟨⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 0 32 1 (by decide))⟩⟩,⟨(jointC h 16 1 32 0 (by decide)),⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 16912449571) (leaf 16912769148))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677491246))))) :=
  ⟨⟨⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 59 0 (by decide)),⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087653934) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 131953073193006) (leaf 136351119769646)))) (.fork (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 113261777895476) (leaf 116560312827956))))) :=
  ⟨⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 61 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩,⟨(jointC h 25 0 32 1 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117659824472116) (leaf 131953475846196)) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 113261912113206) (leaf 116560447045686))) (.fork (leaf 131953610063926) (.fork (leaf 136351656640566) (leaf 138550679928886))))) :=
  ⟨⟨⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 25 0 59 0 (by decide)),⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 32 1 (by decide)),⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩,⟨(jointC h 26 0 55 0 (by decide)),⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475)))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 16912449603))))) :=
  ⟨⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 32 0 59 0 (by decide)),⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16913031292) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 131955220676686) (leaf 136353267253326)))) (.fork (.fork (leaf 138552290541646) (.fork (leaf 131955623329876) (leaf 136353669906516))) (.fork (leaf 138552693194836) (.fork (leaf 131955757547606) (leaf 136353804124246))))) :=
  ⟨⟨⟨(jointC h 32 1 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 42 0 (by decide)),⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 61 0 (by decide)),⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩⟩,⟨(jointC h 41 0 61 0 (by decide)),⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138552827412566) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2236427)))) (.fork (.fork (leaf 2236555) (.fork (leaf 2482187) (leaf 2547851))) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179))))) :=
  ⟨⟨⟨(jointC h 42 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩,⟨(jointC h 55 0 61 0 (by decide)),⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 1 26 0 (by decide))⟩⟩,⟨(endpointC h 4 0 31 0 (by decide)),⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 2728075) (.fork (leaf 2744331) (leaf 3088395)))) (.fork (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3350667))) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3514507))))) :=
  ⟨⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 1 37 0 (by decide)),⟨(endpointC h 4 0 38 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 7 1 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩⟩,⟨(endpointC h 4 0 19 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3530763) (leaf 3580043)) (.fork (leaf 3940491) (.fork (leaf 4071435) (leaf 4071563)))) (.fork (.fork (leaf 4136971) (.fork (leaf 4137099) (leaf 4169867))) (.fork (leaf 20335165456) (.fork (leaf 20737818640) (leaf 20872036368))))) :=
  ⟨⟨⟨(endpointC h 4 0 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 59 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 1 61 1 (by decide))⟩⟩,⟨(endpointC h 7 0 22 0 (by decide)),⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543125008) (leaf 25301221392)) (.fork (leaf 25569656848) (.fork (leaf 25703874576) (leaf 27448705040)))) (.fork (.fork (leaf 28522446864) (.fork (leaf 28925100048) (leaf 29327753232))) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 33891155984))))) :=
  ⟨⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩,⟨(endpointC h 7 0 61 0 (by decide)),⟨(endpointC h 7 0 62 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 19 1 (by decide)),⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩⟩,⟨(endpointC h 7 0 47 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2531475) (.fork (leaf 2629779) (leaf 3088531)))) (.fork (.fork (leaf 3121299) (.fork (leaf 3137683) (leaf 3350675))) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3842195))))) :=
  ⟨⟨⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩,⟨(endpointC h 8 1 25 0 (by decide)),⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 61 0 (by decide)),⟨(endpointC h 8 1 62 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩⟩,⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940499) (leaf 4071571)) (.fork (leaf 4137107) (.fork (leaf 2236451) (leaf 2236579)))) (.fork (.fork (leaf 2482211) (.fork (leaf 2547747) (leaf 2629667))) (.fork (leaf 2629795) (.fork (leaf 2695203) (leaf 2695331))))) :=
  ⟨⟨⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 8 1 59 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 22 0 (by decide)),⟨(endpointC h 16 0 26 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩,⟨(endpointC h 16 1 31 0 (by decide)),⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2727971) (leaf 3088419)) (.fork (leaf 3088547) (.fork (leaf 3285027) (leaf 3285155)))) (.fork (.fork (leaf 3350691) (leaf 3481635)) (.fork (leaf 3481763) (.fork (leaf 3580067) (leaf 3940515))))) :=
  ⟨⟨⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩,⟨(endpointC h 16 1 59 0 (by decide)),⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4136995) (.fork (leaf 4169891) (leaf 18322145326)))) (.fork (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 22348677166))) (.fork (leaf 25301467182) (.fork (leaf 25569902638) (leaf 26912079918))))) :=
  ⟨⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 16 0 59 1 (by decide)),⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 37 0 (by decide))⟩⟩,⟨(endpointC h 22 0 59 0 (by decide)),⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28522692654) (leaf 29327999022)) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 18322194484)))) (.fork (.fork (leaf 20335460404) (.fork (leaf 21543419956) (leaf 22080290868))) (.fork (leaf 22348726324) (.fork (leaf 25301516340) (leaf 25704169524))))) :=
  ⟨⟨⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 25 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 22 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩⟩,⟨(endpointC h 25 0 37 0 (by decide)),⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 32280838196) (.fork (leaf 33354580020) (leaf 33891450932)))) (.fork (.fork (leaf 34159886388) (.fork (leaf 18322210870) (leaf 21543436342))) (.fork (leaf 22080307254) (.fork (leaf 22348742710) (leaf 22482960438))))) :=
  ⟨⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩,⟨(endpointC h 25 0 47 1 (by decide)),⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 61 1 (by decide)),⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩,⟨(endpointC h 26 0 35 0 (by decide)),⟨(endpointC h 26 0 37 0 (by decide)),(endpointC h 26 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23959355446) (leaf 24093573174)) (.fork (leaf 25301532726) (.fork (leaf 25569968182) (leaf 26912145462)))) (.fork (.fork (leaf 27449016374) (.fork (leaf 28522758198) (leaf 28925411382))) (.fork (leaf 32280854582) (.fork (leaf 33354596406) (leaf 34159902774))))) :=
  ⟨⟨⟨(endpointC h 26 0 49 0 (by decide)),(endpointC h 26 0 50 0 (by decide))⟩,⟨(endpointC h 26 0 59 0 (by decide)),⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 11 1 (by decide)),⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 22 1 (by decide))⟩⟩,⟨(endpointC h 26 0 47 1 (by decide)),⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2482243) (.fork (leaf 2482371) (leaf 2531523)))) (.fork (.fork (leaf 2547907) (.fork (leaf 2629699) (leaf 2629827))) (.fork (leaf 2695235) (.fork (leaf 2695363) (leaf 2728003))))) :=
  ⟨⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 1 22 0 (by decide)),(endpointC h 32 1 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 26 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩,⟨(endpointC h 32 0 35 0 (by decide)),⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2728131) (leaf 2744387)) (.fork (leaf 2744515) (.fork (leaf 3088451) (leaf 3088579)))) (.fork (.fork (leaf 3137603) (.fork (leaf 3137731) (leaf 3285059))) (.fork (leaf 3285187) (.fork (leaf 3350595) (leaf 3350723))))) :=
  ⟨⟨⟨(endpointC h 32 1 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 1 38 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 62 0 (by decide)),⟨(endpointC h 32 1 62 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 0 11 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3580099) (.fork (leaf 3940419) (leaf 3940547)))) (.fork (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4137155))) (.fork (leaf 4169795) (.fork (leaf 4169923) (leaf 18322407502))))) :=
  ⟨⟨⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 55 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩,⟨(endpointC h 32 0 61 1 (by decide)),⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20738326606) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 22348939342) (leaf 25301729358)))) (.fork (.fork (leaf 25570164814) (leaf 26912342094)) (.fork (leaf 27449213006) (.fork (leaf 28522954830) (leaf 29328261198))))) :=
  ⟨⟨⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 35 0 (by decide)),⟨(endpointC h 38 0 37 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩,⟨(endpointC h 38 0 11 1 (by decide)),⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 33891663950) (.fork (leaf 34160099406) (leaf 18322456660)))) (.fork (.fork (leaf 20335722580) (.fork (leaf 20872593492) (leaf 21543682132))) (.fork (leaf 22080553044) (.fork (leaf 22348988500) (leaf 25301778516))))) :=
  ⟨⟨⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 59 1 (by decide)),⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 22 0 (by decide)),⟨(endpointC h 41 0 26 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩,⟨(endpointC h 41 0 35 0 (by decide)),⟨(endpointC h 41 0 37 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 29328310356) (.fork (leaf 33354842196) (leaf 18322473046)))) (.fork (.fork (leaf 20335738966) (.fork (leaf 21543698518) (leaf 26912407638))) (.fork (leaf 28523020374) (.fork (leaf 33354858582) (leaf 34160164950))))) :=
  ⟨⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 25 1 (by decide)),⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 22 0 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩,⟨(endpointC h 42 0 19 1 (by decide)),⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 42 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17517379696) (leaf 18322686064)) (.fork (leaf 20335951984) (.fork (leaf 20738605168) (leaf 20872822896)))) (.fork (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 22349217904))) (.fork (leaf 22483435632) (.fork (leaf 22886088816) (leaf 23020306544))))) :=
  ⟨⟨⟨(endpointC h 55 0 1 0 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩,⟨(endpointC h 55 0 22 0 (by decide)),⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 26 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 37 0 (by decide))⟩⟩,⟨(endpointC h 55 0 38 0 (by decide)),⟨(endpointC h 55 0 41 0 (by decide)),(endpointC h 55 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25302007920) (leaf 25704661104)) (.fork (leaf 26912620656) (.fork (leaf 27449491568) (leaf 27717927024)))) (.fork (.fork (leaf 28523233392) (.fork (leaf 28791668848) (leaf 28925886576))) (.fork (leaf 29328539760) (.fork (leaf 31476023408) (leaf 32281329776))))) :=
  ⟨⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 62 0 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 13 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 19 1 (by decide)),⟨(endpointC h 55 0 21 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩⟩,⟨(endpointC h 55 0 25 1 (by decide)),⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32549765232) (leaf 33355071600)) (.fork (leaf 33891942512) (.fork (leaf 34160377968) (leaf 18322751608)))) (.fork (.fork (leaf 20336017528) (.fork (leaf 20738670712) (leaf 20872888440))) (.fork (leaf 21543977080) (.fork (leaf 22080847992) (leaf 22349283448))))) :=
  ⟨⟨⟨(endpointC h 55 0 49 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩,⟨(endpointC h 55 0 59 1 (by decide)),⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 22 0 (by decide)),⟨(endpointC h 59 0 25 0 (by decide)),(endpointC h 59 0 26 0 (by decide))⟩⟩,⟨(endpointC h 59 0 31 0 (by decide)),⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22483501176) (leaf 26912686200)) (.fork (leaf 27449557112) (.fork (leaf 28523298936) (leaf 29328605304)))) (.fork (.fork (leaf 32281395320) (.fork (leaf 33355137144) (leaf 34160443512))) (.fork (leaf 17517478012) (.fork (leaf 18322784380) (leaf 20336050300))))) :=
  ⟨⟨⟨(endpointC h 59 0 38 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩,⟨(endpointC h 59 0 11 1 (by decide)),⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 47 1 (by decide)),⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩⟩,⟨(endpointC h 61 0 1 0 (by decide)),⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20872921212) (leaf 21544009852)) (.fork (leaf 22080880764) (.fork (leaf 22349316220) (leaf 23020404860)))) (.fork (.fork (leaf 25302106236) (.fork (leaf 25704759420) (leaf 26912718972))) (.fork (leaf 27449589884) (.fork (leaf 28523331708) (leaf 28925984892))))) :=
  ⟨⟨⟨(endpointC h 61 0 26 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 35 0 (by decide)),⟨(endpointC h 61 0 37 0 (by decide)),(endpointC h 61 0 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 59 0 (by decide)),⟨(endpointC h 61 0 62 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩,⟨(endpointC h 61 0 11 1 (by decide)),⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29328638076) (leaf 31073468540)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828)))) (.fork (.fork (leaf 46440415236) (leaf 7291573)) (.fork (leaf 7586683) (.fork (leaf 46708883464) (leaf 64700539577))))) :=
  ⟨⟨⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 38 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩,⟨⟨(missingC h 1 (by decide)),(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 1 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 2 1 (by decide) (by decide)),⟨(missingC h 3 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 3 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46843117578) (leaf 67250987707)) (.fork (leaf 8504299) (.fork (leaf 47111585806) (leaf 72217649855)))) (.fork (.fork (leaf 9110581) (.fork (leaf 47380054034) (leaf 77184312003))) (.fork (leaf 9716863) (.fork (leaf 47648522262) (leaf 82150974151))))) :=
  ⟨⟨⟨(missingC h 4 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 3 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 3 (by decide) (by decide)),⟨(missingC h 6 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 6 4 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 4 (by decide) (by decide)),⟨(missingC h 8 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 5 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 5 (by decide) (by decide)),⟨(missingC h 10 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 10 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10323145) (leaf 10618093)) (.fork (leaf 10913041) (.fork (leaf 11207989) (leaf 11502937)))) (.fork (.fork (leaf 48453926946) (.fork (leaf 96782492371) (leaf 48588161060))) (.fork (leaf 99332940501) (.fork (leaf 12420553) (leaf 12715501))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 6 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 6 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 6 (by decide) (by decide))⟩⟩⟩,⟨⟨(missingC h 16 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 7 (by decide)),(missingC h 17 (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 8 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 8 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48990863402) (leaf 106715816667)) (.fork (leaf 13321783) (.fork (leaf 13616731) (leaf 13911679)))) (.fork (.fork (leaf 14206627) (.fork (leaf 14501575) (leaf 14796523))) (.fork (leaf 15091471) (.fork (leaf 50064736314) (leaf 126179762923))))) :=
  ⟨⟨⟨(missingC h 20 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 9 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 9 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 9 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 9 (by decide) (by decide)),⟨(missingC h 28 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 50198970428) (leaf 128730211053)) (.fork (leaf 16009087) (.fork (leaf 16304035) (leaf 50601672770)))) (.fork (.fork (leaf 136113087219) (.fork (leaf 16910317) (leaf 17205265))) (.fork (leaf 17500213) (.fork (leaf 17795161) (leaf 18090109))))) :=
  ⟨⟨⟨(missingC h 29 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 11 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 11 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 11 (by decide) (by decide)),(missingC h 32 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 12 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 12 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 12 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 12 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18385057) (leaf 18680005)) (.fork (leaf 18974953) (.fork (leaf 19269901) (leaf 19564849)))) (.fork (.fork (leaf 19859797) (.fork (leaf 52212482138) (leaf 165241889547))) (.fork (leaf 52346716252) (.fork (leaf 167792337677) (leaf 20777413))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 12 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 12 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 12 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 12 (by decide) (by decide)),⟨(missingC h 44 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 13 (by decide))⟩⟩,⟨(missingC h 45 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 45 14 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 14 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21072361) (leaf 21367309)) (.fork (leaf 21662257) (.fork (leaf 21957205) (leaf 22252153)))) (.fork (.fork (leaf 53286355050) (.fork (leaf 184840069915) (leaf 53420589164))) (.fork (leaf 187390518045) (.fork (leaf 23169769) (leaf 53689057392))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 14 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 14 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide) (by decide))⟩⟩⟩,⟨⟨(missingC h 52 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 15 (by decide)),(missingC h 53 (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide) (by decide)),(missingC h 55 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 192357180193) (leaf 53823291506)) (.fork (leaf 194907628323) (.fork (leaf 24087385) (leaf 24382333)))) (.fork (.fork (leaf 24677281) (.fork (leaf 24972229) (leaf 25267177))) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide)),(missingC h 56 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72022507954179) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 11545476112387)))) (.fork (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4227333) (leaf 4243717))) (.fork (leaf 4276485) (.fork (leaf 4342021) (leaf 4374789)))))) (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 40133315338247))) (.fork (leaf 40133852209159) (.fork (leaf 40133315338245) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 653673445696395303623195672580)) (.fork (leaf 18143619719177) (.fork (leaf 44535120011273) (leaf 4227337)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 41233498071043))) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530540958528860065840054278) (leaf 668530539777937239348428750854))))) (.fork (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 18143082831881)))) (.fork (.fork (leaf 44532435656719) (.fork (leaf 79716807745551) (leaf 79716807745549))) (.fork (leaf 79716807745545) (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801122309)))) (.fork (.fork (leaf 683387635040034771392100712452) (.fork (leaf 683387633859443150674689409028) (leaf 64327134912533))) (.fork (leaf 4227349) (.fork (leaf 4325653) (leaf 47830433718279)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832446984199)) (.fork (leaf 688339999733882083300511727622) (.fork (leaf 65426780774423) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (leaf 4325655)) (.fork (leaf 84114854322199) (.fork (leaf 18143619751945) (leaf 84114854322197))))) (.fork (.fork (.fork (leaf 31337759285257) (leaf 84114854322185)) (.fork (leaf 84116465000473) (.fork (leaf 84118612484121) (leaf 693273020434023940974270644232)))) (.fork (.fork (leaf 35737953378329) (.fork (leaf 4276505) (leaf 85216110829595))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 18143888236565) (leaf 51129505521691)))) (.fork (.fork (leaf 18144022454295) (.fork (leaf 34636831121435) (leaf 34636696870927))) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 53330676293649) (.fork (leaf 713101823203087120943374598160) (leaf 4227361)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 29140078338053))) (.fork (leaf 55528894341157) (.fork (leaf 727958917284696616160911966214) (leaf 727958917284660587363893002246))))))) (.fork (.fork (.fork (.fork (.fork (leaf 727958915513773156287776047110) (leaf 34638307647527)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4358439)))) (.fork (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 95111044505643))) (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773))))) (.fork (.fork (.fork (leaf 95115071037483) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253)))) (.fork (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))))) (.fork (.fork (.fork (.fork (leaf 61026049777679) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662))) (.fork (leaf 4210991) (.fork (leaf 4292911) (leaf 4358447))))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605713) (.fork (leaf 32439284441139) (leaf 63225610018867)))) (.fork (.fork (leaf 757673105447744465411428859922) (.fork (leaf 31339772813363) (leaf 4358451))) (.fork (leaf 99513654485043) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 4243765)))) (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406))))) (.fork (.fork (.fork (leaf 35738356228151) (leaf 66528439902263)) (.fork (leaf 4210999) (.fork (leaf 4374839) (leaf 35737953558581)))) (.fork (.fork (leaf 66524279136309) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (leaf 66524279136281) (.fork (leaf 35737953542169) (leaf 66524816023605)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 70926620696633)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (leaf 35738356244535) (.fork (leaf 35738356244527) (leaf 69823350956091))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 69823216705591)))) (.fork (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 69823216607263))) (.fork (leaf 70927023349823) (.fork (leaf 70922862583841) (leaf 70922862534689))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4374849))))) (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 46734143692805) (.fork (leaf 46734412128261) (leaf 44535388905541)))))) (.fork (.fork (.fork (.fork (leaf 48933972287557) (leaf 51132995575877)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 47834057990151))) (.fork (leaf 56630151012359) (.fork (leaf 44535523123271) (leaf 48934106505287))))) (.fork (.fork (.fork (leaf 48933166964805) (leaf 57729259987013)) (.fork (leaf 57729796874309) (.fork (leaf 48933166948361) (leaf 57729259970569)))) (.fork (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66527500640329) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4391243)))) (.fork (.fork (leaf 59928551710789) (.fork (leaf 59929625468997) (leaf 822053845287203943693542785036))) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)))))) (.fork (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245))) (.fork (leaf 43435743043599) (.fork (leaf 52232104534031) (leaf 61028197556239))))) (.fork (.fork (.fork (leaf 52232104501263) (leaf 61028197523471)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))) (.fork (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))) (.fork (leaf 69826438225999) (.fork (leaf 4211023) (leaf 44535523156041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 44535523123217)) (.fork (leaf 44535388905489) (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522)))) (.fork (.fork (leaf 836910939368709852820780105746) (.fork (leaf 4211027) (leaf 4325715))) (.fork (leaf 4391251) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612))))) (.fork (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 66528305946709) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4391253) (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654))) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 846786653651262990050518417430) (leaf 4211031)))))) (.fork (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (leaf 66526426767385) (.fork (leaf 52233044189211) (leaf 51133398278171))))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909840411) (.fork (leaf 67626072629275) (leaf 51133398294605)))) (.fork (.fork (leaf 68725718605901) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (leaf 68725718491165) (.fork (leaf 861672762837928402911926845468) (leaf 4227421)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4342109)) (.fork (leaf 4391261) (.fork (leaf 69825364451407) (leaf 69825364418639)))) (.fork (.fork (leaf 69825364353055) (leaf 4366867)) (.fork (leaf 124802288115811) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 881482221023039860632889884708))) (.fork (leaf 4358501) (.fork (leaf 4391269) (leaf 61029942616163)))))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 56631493189671)))) (.fork (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4211047) (leaf 66527500755017))) (.fork (leaf 66527500738633) (.fork (leaf 891386950410734484999266664488) (leaf 4276585))))) (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 59930564993069) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 69826438324303) (.fork (leaf 69826438324271) (leaf 69826438291535))) (.fork (leaf 69826438291503) (.fork (leaf 69826438094895) (leaf 4334095))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 64329148555347) (.fork (leaf 67627952005219) (leaf 65428660183123)))) (.fork (.fork (leaf 68727597867123) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (leaf 64329148440629) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461)))) (.fork (.fork (leaf 64328208916533) (.fork (leaf 921101138278638931019851006004) (leaf 921101138278652443468940214356))) (.fork (leaf 4227445) (.fork (leaf 4325749) (leaf 4391285)))))) (.fork (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377399)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975260727))) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 70927023808631))))) (.fork (.fork (.fork (leaf 66528306077753) (leaf 66528305946681)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))) (.fork (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 69827377979507) (leaf 69827377979499)))) (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (.fork (leaf 137997098901611) (leaf 137997098901563))))) (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 137997233119347) (.fork (leaf 69827243630683) (leaf 69827243630651)))) (.fork (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 137997233119291))) (.fork (leaf 70927023841403) (.fork (leaf 940910596906454227163330347068) (leaf 4243837)))))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 70927023825015)))) (.fork (.fork (leaf 70927023825007) (.fork (leaf 70927023792239) (leaf 945862961526514563876414799934))) (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 4391295))))) (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841345)) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 74225961426947)))) (.fork (.fork (leaf 76424984682499) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 81922811273347)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 960700713901814876047806603268) (leaf 4424069))) (.fork (leaf 4473221) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 965653078595662189055595044870)))) (.fork (.fork (leaf 4407687) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 92919001325703) (.fork (leaf 84122371432581) (leaf 92918464454789)))))) (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 110512261243017) (.fork (leaf 88520954880137) (leaf 101716168220809)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 95118293049477) (leaf 980510172086854270676569718796)) (.fork (leaf 4424077) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (leaf 985462537371051437238592258062) (.fork (leaf 985462536780692576485103419406) (leaf 131405532487823))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 88520417943569) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 123709085196433))))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 86321931657349)))))) (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 101716973527189) (leaf 119311307055253))) (.fork (leaf 134704470073493) (.fork (leaf 4571541) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 118207768879239)) (.fork (leaf 119311441272983) (.fork (leaf 101715094462613) (leaf 119307280490633)))) (.fork (.fork (leaf 119307280490521) (.fork (leaf 119309428006937) (leaf 1010224360840251973481186525208))) (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 1010224360840251973481320841352) (.fork (leaf 123709622067353) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4571545) (leaf 87421711769627))))) (.fork (.fork (.fork (leaf 86322065793051) (leaf 102814874558491)) (.fork (leaf 120407060602907) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4571547))) (.fork (leaf 121506572230805) (.fork (leaf 1020129090227928585098253926428) (leaf 4440477)))))) (.fork (.fork (.fork (.fork (leaf 122606352326811) (leaf 87421577519247)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 88521357598865)))) (.fork (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 88521223381137))) (.fork (leaf 123705863938201) (.fork (leaf 123705863938193) (leaf 123705863905425))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 4407719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4555175)) (.fork (leaf 4571559) (.fork (leaf 128105521160359) (leaf 128104447402121)))) (.fork (.fork (leaf 128104984289417) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 136904835539113) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643)))))) (.fork (.fork (.fork (.fork (leaf 129204361732267) (leaf 97318390292525)) (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485)))) (.fork (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029))))) (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))) (.fork (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424109) (leaf 96218744414351))) (.fork (leaf 131403384938639) (.fork (leaf 96218475782191) (leaf 131403384938543))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))) (.fork (leaf 97318524526761) (.fork (leaf 97318524526737) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (.fork (leaf 102816485367859) (leaf 133602810945587)))) (.fork (.fork (leaf 134702322327605) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (leaf 1079557465668652625655669882932) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)))))) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 136905640845493)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4522421) (.fork (leaf 4571573) (leaf 106115288703129))) (.fork (leaf 101716973658265) (.fork (leaf 136901614280873) (leaf 136901614280857))))) (.fork (.fork (.fork (leaf 106115288604825) (leaf 136901614182553)) (.fork (leaf 138001528610971) (.fork (leaf 103916399665325) (leaf 139100906021037)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 139100905971885) (leaf 139100905906333))) (.fork (leaf 1104319288916514748262704726078) (.fork (leaf 4407743) (leaf 4489663))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 1119166711812874212685653246020)))) (.fork (.fork (leaf 1119161876109595754168954421316) (leaf 1119166712108040133912984830020)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))))) (.fork (.fork (.fork (leaf 4587973) (leaf 1124119076801860423673539772486)) (.fork (leaf 4407751) (.fork (leaf 4587975) (leaf 1134023806189555049689116655690)))) (.fork (.fork (leaf 4407755) (.fork (leaf 131406606491791) (leaf 1143928535577249675704961974350))) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)))))) (.fork (.fork (.fork (.fork (leaf 123710025113807) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 132506252353743) (leaf 123709085573265)))) (.fork (.fork (leaf 132505178595473) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (leaf 132506252353681) (.fork (leaf 1148880899717676649354309533776) (leaf 141303419248849))))) (.fork (.fork (.fork (leaf 4489681) (leaf 4587985)) (.fork (leaf 133605092925651) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034520660)))) (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621))) (.fork (leaf 136905641107669) (.fork (leaf 4440533) (leaf 4473301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804653068499) (leaf 122609976631447)) (.fork (leaf 122609976631383) (.fork (leaf 122609976139863) (leaf 1163730740281207899548793618518)))) (.fork (.fork (leaf 123710025179351) (.fork (leaf 4407767) (leaf 123709622509781))) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026649)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 122610379350171))) (.fork (leaf 138003542139035) (.fork (leaf 123709890978005) (leaf 139103322218715)))))) (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 1178595087880760525202285363292)))) (.fork (.fork (leaf 141304224555229) (.fork (leaf 4440541) (leaf 123710025195735))) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4407775) (.fork (leaf 123710025212065) (leaf 123710025113761)))) (.fork (.fork (leaf 123709890961617) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 129208120270947) (.fork (leaf 133606166782051) (leaf 127008828317795))))) (.fork (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 1198399711211152762293703704676)))))) (.fork (.fork (.fork (.fork (leaf 4588005) (leaf 131407277777123)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (leaf 136904835915945) (.fork (leaf 132506789388457) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 1208304440598833875863278780520) (.fork (leaf 4424169) (leaf 138004750229731)))) (.fork (.fork (leaf 131407411962059) (.fork (leaf 138004481728683) (leaf 132507057873069))) (.fork (leaf 139104127639725) (.fork (leaf 132507057823917) (leaf 139104396091565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104127590573) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507192058031)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902752075886))) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4588015))))) (.fork (.fork (.fork (leaf 132507192107241) (leaf 141303419363565)) (.fork (leaf 141303419363561) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945)))))) (.fork (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 135805995344051) (.fork (leaf 138005018599603) (leaf 139104933028083))))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576181) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 139104664461493) (leaf 139104664330421))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224751861) (leaf 136905775538391)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4522487) (leaf 4555255)) (.fork (leaf 4588023) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489))) (.fork (leaf 4588025) (.fork (leaf 139105067229403) (leaf 139105067229371)))))) (.fork (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163835)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555)))) (.fork (.fork (leaf 138005018271867) (.fork (leaf 141304224768237) (leaf 141304224768189))) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4588029)))) (.fork (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751841))) (.fork (leaf 141304224686305) (.fork (leaf 141303956250849) (leaf 1089541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1138699) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))))) (.fork (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1531963) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (leaf 1581121) (.fork (leaf 1597507) (leaf 1613893))) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))))) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297))) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))))) (.fork (.fork (.fork (leaf 1925227) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 1990771) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701))) (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 96216998600721)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99515533533201) (leaf 137998441078801)) (.fork (leaf 96217535471641) (.fork (leaf 98416558759961) (leaf 99516070404121)))) (.fork (.fork (leaf 117108256710681) (leaf 137998977949721)) (.fork (leaf 138000722780211) (.fork (leaf 9664815120) (leaf 1138723))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14228217940)))))) (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 10939924496))) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))))) (.fork (.fork (.fork (leaf 13087408144) (leaf 113259361976336)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 131951059927056)))) (.fork (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 12080799796))) (.fork (leaf 12215017526) (.fork (leaf 14228283476) (leaf 14362501206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107331696) (leaf 16644202616)) (.fork (leaf 16912638076) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13825064995) (leaf 13825761358))))) (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 16912449571) (leaf 16912769148))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677491246)))))) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 131953073193006) (leaf 136351119769646)))) (.fork (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 113261777895476) (leaf 116560312827956))))) (.fork (.fork (.fork (leaf 117659824472116) (leaf 131953475846196)) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 113261912113206) (leaf 116560447045686))) (.fork (leaf 131953610063926) (.fork (leaf 136351656640566) (leaf 138550679928886)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475)))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 16912449603))))) (.fork (.fork (.fork (leaf 16913031292) (leaf 116562057658446)) (.fork (leaf 117661569302606) (.fork (leaf 131955220676686) (leaf 136353267253326)))) (.fork (.fork (leaf 138552290541646) (.fork (leaf 131955623329876) (leaf 136353669906516))) (.fork (leaf 138552693194836) (.fork (leaf 131955757547606) (leaf 136353804124246)))))) (.fork (.fork (.fork (.fork (leaf 138552827412566) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2236427)))) (.fork (.fork (leaf 2236555) (.fork (leaf 2482187) (leaf 2547851))) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179))))) (.fork (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 2728075) (.fork (leaf 2744331) (leaf 3088395)))) (.fork (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3350667))) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3514507))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3530763) (leaf 3580043)) (.fork (leaf 3940491) (.fork (leaf 4071435) (leaf 4071563)))) (.fork (.fork (leaf 4136971) (.fork (leaf 4137099) (leaf 4169867))) (.fork (leaf 20335165456) (.fork (leaf 20737818640) (leaf 20872036368))))) (.fork (.fork (.fork (leaf 21543125008) (leaf 25301221392)) (.fork (leaf 25569656848) (.fork (leaf 25703874576) (leaf 27448705040)))) (.fork (.fork (leaf 28522446864) (.fork (leaf 28925100048) (leaf 29327753232))) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 33891155984)))))) (.fork (.fork (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2531475) (.fork (leaf 2629779) (leaf 3088531)))) (.fork (.fork (leaf 3121299) (.fork (leaf 3137683) (leaf 3350675))) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3842195))))) (.fork (.fork (.fork (leaf 3940499) (leaf 4071571)) (.fork (leaf 4137107) (.fork (leaf 2236451) (leaf 2236579)))) (.fork (.fork (leaf 2482211) (.fork (leaf 2547747) (leaf 2629667))) (.fork (leaf 2629795) (.fork (leaf 2695203) (leaf 2695331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2727971) (leaf 3088419)) (.fork (leaf 3088547) (.fork (leaf 3285027) (leaf 3285155)))) (.fork (.fork (leaf 3350691) (leaf 3481635)) (.fork (leaf 3481763) (.fork (leaf 3580067) (leaf 3940515))))) (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4136995) (.fork (leaf 4169891) (leaf 18322145326)))) (.fork (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 22348677166))) (.fork (leaf 25301467182) (.fork (leaf 25569902638) (leaf 26912079918)))))) (.fork (.fork (.fork (.fork (leaf 28522692654) (leaf 29327999022)) (.fork (leaf 33354530862) (.fork (leaf 33891401774) (leaf 18322194484)))) (.fork (.fork (leaf 20335460404) (.fork (leaf 21543419956) (leaf 22080290868))) (.fork (leaf 22348726324) (.fork (leaf 25301516340) (leaf 25704169524))))) (.fork (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 32280838196) (.fork (leaf 33354580020) (leaf 33891450932)))) (.fork (.fork (leaf 34159886388) (.fork (leaf 18322210870) (leaf 21543436342))) (.fork (leaf 22080307254) (.fork (leaf 22348742710) (leaf 22482960438))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23959355446) (leaf 24093573174)) (.fork (leaf 25301532726) (.fork (leaf 25569968182) (leaf 26912145462)))) (.fork (.fork (leaf 27449016374) (.fork (leaf 28522758198) (leaf 28925411382))) (.fork (leaf 32280854582) (.fork (leaf 33354596406) (leaf 34159902774))))) (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2482243) (.fork (leaf 2482371) (leaf 2531523)))) (.fork (.fork (leaf 2547907) (.fork (leaf 2629699) (leaf 2629827))) (.fork (leaf 2695235) (.fork (leaf 2695363) (leaf 2728003)))))) (.fork (.fork (.fork (.fork (leaf 2728131) (leaf 2744387)) (.fork (leaf 2744515) (.fork (leaf 3088451) (leaf 3088579)))) (.fork (.fork (leaf 3137603) (.fork (leaf 3137731) (leaf 3285059))) (.fork (leaf 3285187) (.fork (leaf 3350595) (leaf 3350723))))) (.fork (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3580099) (.fork (leaf 3940419) (leaf 3940547)))) (.fork (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4137155))) (.fork (leaf 4169795) (.fork (leaf 4169923) (leaf 18322407502))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 20738326606) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 22348939342) (leaf 25301729358)))) (.fork (.fork (leaf 25570164814) (leaf 26912342094)) (.fork (leaf 27449213006) (.fork (leaf 28522954830) (leaf 29328261198))))) (.fork (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 33891663950) (.fork (leaf 34160099406) (leaf 18322456660)))) (.fork (.fork (leaf 20335722580) (.fork (leaf 20872593492) (leaf 21543682132))) (.fork (leaf 22080553044) (.fork (leaf 22348988500) (leaf 25301778516)))))) (.fork (.fork (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 29328310356) (.fork (leaf 33354842196) (leaf 18322473046)))) (.fork (.fork (leaf 20335738966) (.fork (leaf 21543698518) (leaf 26912407638))) (.fork (leaf 28523020374) (.fork (leaf 33354858582) (leaf 34160164950))))) (.fork (.fork (.fork (leaf 17517379696) (leaf 18322686064)) (.fork (leaf 20335951984) (.fork (leaf 20738605168) (leaf 20872822896)))) (.fork (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 22349217904))) (.fork (leaf 22483435632) (.fork (leaf 22886088816) (leaf 23020306544))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25302007920) (leaf 25704661104)) (.fork (leaf 26912620656) (.fork (leaf 27449491568) (leaf 27717927024)))) (.fork (.fork (leaf 28523233392) (.fork (leaf 28791668848) (leaf 28925886576))) (.fork (leaf 29328539760) (.fork (leaf 31476023408) (leaf 32281329776))))) (.fork (.fork (.fork (leaf 32549765232) (leaf 33355071600)) (.fork (leaf 33891942512) (.fork (leaf 34160377968) (leaf 18322751608)))) (.fork (.fork (leaf 20336017528) (.fork (leaf 20738670712) (leaf 20872888440))) (.fork (leaf 21543977080) (.fork (leaf 22080847992) (leaf 22349283448)))))) (.fork (.fork (.fork (.fork (leaf 22483501176) (leaf 26912686200)) (.fork (leaf 27449557112) (.fork (leaf 28523298936) (leaf 29328605304)))) (.fork (.fork (leaf 32281395320) (.fork (leaf 33355137144) (leaf 34160443512))) (.fork (leaf 17517478012) (.fork (leaf 18322784380) (leaf 20336050300))))) (.fork (.fork (.fork (leaf 20872921212) (leaf 21544009852)) (.fork (leaf 22080880764) (.fork (leaf 22349316220) (leaf 23020404860)))) (.fork (.fork (leaf 25302106236) (.fork (leaf 25704759420) (leaf 26912718972))) (.fork (leaf 27449589884) (.fork (leaf 28523331708) (leaf 28925984892)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29328638076) (leaf 31073468540)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828)))) (.fork (.fork (leaf 46440415236) (leaf 7291573)) (.fork (leaf 7586683) (.fork (leaf 46708883464) (leaf 64700539577))))) (.fork (.fork (.fork (leaf 46843117578) (leaf 67250987707)) (.fork (leaf 8504299) (.fork (leaf 47111585806) (leaf 72217649855)))) (.fork (.fork (leaf 9110581) (.fork (leaf 47380054034) (leaf 77184312003))) (.fork (leaf 9716863) (.fork (leaf 47648522262) (leaf 82150974151)))))) (.fork (.fork (.fork (.fork (leaf 10323145) (leaf 10618093)) (.fork (leaf 10913041) (.fork (leaf 11207989) (leaf 11502937)))) (.fork (.fork (leaf 48453926946) (.fork (leaf 96782492371) (leaf 48588161060))) (.fork (leaf 99332940501) (.fork (leaf 12420553) (leaf 12715501))))) (.fork (.fork (.fork (leaf 48990863402) (leaf 106715816667)) (.fork (leaf 13321783) (.fork (leaf 13616731) (leaf 13911679)))) (.fork (.fork (leaf 14206627) (.fork (leaf 14501575) (leaf 14796523))) (.fork (leaf 15091471) (.fork (leaf 50064736314) (leaf 126179762923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 50198970428) (leaf 128730211053)) (.fork (leaf 16009087) (.fork (leaf 16304035) (leaf 50601672770)))) (.fork (.fork (leaf 136113087219) (.fork (leaf 16910317) (leaf 17205265))) (.fork (leaf 17500213) (.fork (leaf 17795161) (leaf 18090109))))) (.fork (.fork (.fork (leaf 18385057) (leaf 18680005)) (.fork (leaf 18974953) (.fork (leaf 19269901) (leaf 19564849)))) (.fork (.fork (leaf 19859797) (.fork (leaf 52212482138) (leaf 165241889547))) (.fork (leaf 52346716252) (.fork (leaf 167792337677) (leaf 20777413)))))) (.fork (.fork (.fork (.fork (leaf 21072361) (leaf 21367309)) (.fork (leaf 21662257) (.fork (leaf 21957205) (leaf 22252153)))) (.fork (.fork (leaf 53286355050) (.fork (leaf 184840069915) (leaf 53420589164))) (.fork (leaf 187390518045) (.fork (leaf 23169769) (leaf 53689057392))))) (.fork (.fork (.fork (leaf 192357180193) (leaf 53823291506)) (.fork (leaf 194907628323) (.fork (leaf 24087385) (leaf 24382333)))) (.fork (.fork (leaf 24677281) (.fork (leaf 24972229) (leaf 25267177))) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [290167876593017188353740807,43893531317140859200334999466348553,513829190448619188720341004,62721974620447916003349,249914984625695158228834904699001540639,337644682622688423273183280481670402080,26611551472501694385986224773140515,200727545178449032575217684647669960744,43974660955555465882030788471492649,4476666847251496850742612987946,769630769195,204715715923834479875035254791665913902,26611551468874179003327384360587311,180786690887054981592196098807461842992,43567507215594198805125342282715190,227315350190570389196951895310477332535,42512821916204311943080085215842360,180786690887057399296261342489443831866,206045106109574001498458168018311352379,2341300876828104719811335405163223560130620,180786690887057399296261375476134842430,32886730854116157514563312765433374896712696565826,25151990491887668129870123727786053,329669314529127012267222960764056244294,40161567950068951842328705229721673,334986226631124635566015799560618381386,22068687851214777970012097658523737,204715716399240931661029344854877540443,43567269502090665129625028923592798,206045106198743160584691743550461382753,4753999269073820604872522731621,3169205089899514502266808701030,140940972136,145237708905,110339657835,281815159004971260743622292214492958829,252573765135816230549585931148931764334,337644682622678749505226878858565652592,24989711405599679413259709092335730,147387617395,42269670743487100654289191162679414,149531234423,129667010680,146314006649,139865002106,212692057483959033993285391561339703419,310729357443093595971653757,133428187263,3347527697054309484932488564864,129667797122,146311647363,146312695940,334985983202574757716887362800646361221,142013272198,1287211731688800043706501192404475069912759643485245578,3288099320137791868688260272267,329669314647975301553575518833496035468,3288099321908733349556975440013,1484759985806680735895459857299617038740705919328587919,3723878398533872701730916634770,30506011848043778176203174583111828,3268289863133344097525284802709,26854801702185222375792807223038105,47868906886961167018766050741913423851651367800988,212692057929625910616795628322530791582,39674790119581311752153971198857402,212692057483959033993285395959386706131,413071464484523509888415437607548815092770489349467351709050638580,220668398984603230484223859161219600652,25962752021863400093065534578921744,186099059659935641976475227023529480480,329669314608361220000863099292069925183,3169205088866370713557492830551,2177964678688214697677821434983189379027289,165503815042186733374693632004379283852,3424326293571614516316026252419117011301946513592244304661788257718675,209004190203027195483829063202642501465242642108880671530757198234,26936109646286007343011323707789723,220668399459944399538034935507264639390,43162096766047774152942870219264415,27720446625520359247377240378878241604122685150189278004452211967193256357,24989711368122979023220606944547256,24990355211791360284353322327609793,751328401830199965595201289394025873053751355124289987,43242750948432238402841872903016901,180786690857339584946068513693184037318,3424326293571614516316026252419117011301946513592244304661790405857735,3383843581814885526039235523575117824238976447214974048840497512223190,563780948439,28052080996938666117660887059817406556585708138251879753901076065782501883,27720446625520359247377242205844523916981907803238870129762700493161501183]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 327494292296585433653925185190283494399466598912569831966959800844898716043884994722765346396069918449699399717187971589419920577133480919556094517399289722300598650902015367855641505033989828629486818263833179443402342910612597593323290160556723668300372164299117905127782049524355883902311225525434516657682314828378179463648980302065888217548469670435644978524441498472731940935472831349449274973058219727243873076442007155532682128963148970585410527464252571857939560094143189726222019098694528284584130870308763229518595147240785980627575041582443907705133941182785363121465886653163569309484286596131427302968468556330655569226205944896266686493094953924372643091752168855842918115913446124880639670301144251845231781803958942706249061439059851204500754725643396629689016441180360942300574159594798573782104679026304373161500185998124561746017703586284517289061139389437853984867587649236193019173435240912094079564959201131951135257724448507874154181884303780484237842981199652328502545013217882860677993635516673111677923907847242045685026598788851482197804609787745552546693864740806819127322229169329469415349474212310353610304224217826778298756106501045485524885334823259419832784759962412385827326906748272560905342598640165776650946352258103249107855174582613683070685382239444213012157580668090368912434464189201162298975375055490110746039028543948551408443936806341579500935135304694006012963738735891213272482924148866419282184571796378432439312626179956845822673968351781342408876609447271321450313868350589423329983407869465288282708555765960248026743894600571977937841291589371649581440245395686963344967206951138106714433025259155059200028724281262888991215096325699549913194931748845675659255104342856764213216220993328864160006747093257544907613289679276066319563248074189664381365445311224960071386494900825691711677817604267158105562845601654820655951315178273199131203964428217111152967704890485762947123282297636814336793055429412140353968924598893354118706294047360277802345485491037139474933769227220423013537638361122394444330384108990830241724847243814808450375132291052659594546436544781601063124459429374784918826585228312535615744220316748199655434401185683052536066884301384074027434630746378042959921606046508259448958354182187775764254743308686464815926550656502069029786254410462828533098342661160876366467040169223369892322858643699258421701246646286337849933060067644105522279803670542857565428117080077375139855700404499170318189547201871333744548954504492624741022461083022026414918441714071165639190552423900913824149007121960366226414435909576165954309606350789784060280343684603277731209305723132950710535481715548517132801022486908936311395162603707555559136072249627782412551862172098460254484679658104385939756653410192053262445295056677318648828120287844567364274260546423148567811059209028787323989268650280601832258806943615366863079796212989457484345933197631486638083229749939281955419666133846280456551297718295307458142666470003949902577763442146723911640269669732741755220450150225029696616025788293547014396186237113645080613180396363684802381683708863172995459693619846521293383765265537397639547605391518159050227401057087473040735413864937023789872542847554256747999035492396558900400221428741410584879874052094)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [329669314608361220000863092695000158736,271180037251692689122488069898568995345,30830530399284353119650688324735506,41216362200273177273388948142854677,3723878398533908730527130325533,265862475835286759219624245176182510116,38944454997077333360948870497735207,25962752089563983969351706162401834,289791500535351403257753963260164870701,568963797582306763291770887605380783483705953431180557242640365077257490993467523872830171368386144408111,40242836246231324739646833957540400,2911758289621937579575088452145,69453588502791748512921123805275496195017267272746303013652150371847286125267424023324815086258131507,289791500822561956476607493682885169716,2341300881777161219535163002771723456516661,34887794776707811614253449079099959,25962752089563983807211123655053881,41657524977320113908159717963498964063937754141247,2795589178279578608735842149644263346977369473755260228160,42594189297145527381072347183256130,35374632025900666463176820036080196,4575714140242945341170752361029,329669314529129430118844100839923421767,277024464474870885120632468896536578533773956059264259362946934481023077247983359775642184,44542568424457712653901311507501642,113278777098418822272698911679437475072252835992142,200727545010123037155373195676716569167,206045106198739534249954757431967027793,2753282619418823563321563877970,1644360053834124851059899494347431228150355,23447356888771741744569669006987862,41945152189828673927506035142103639,38182550829012299155496851495544640395261650536475871774713834321311410885185334918541314169641795050547480793694,2693952182760441666778899550818,273045878583592591983389410911362011812970306852885477623423222665877801271883092771377765,2911758290802529200292499755622,2373977959347879584934389398718513078211177,26611551472501694331934218119287402,2674044785497858175912212894315,24502874215648174456366869068976750,24502874146735860711267074377716335,5031294213457524220588436394612,26936099741556029352577140663915133,265862475865002157194043504385235358337,380176407275923842260080016913644009504578146004177538,180786690877146625427060612515202601603,25962752089563983933327306921513605,180786690887057403723516010550748517002,30506011848043778158188776342065805,25962752096817538833002882751959698,367262208669,455856722593,484851290786,592775516838,612105228967,631434941096,650764653225,700161626795,719492518572,42837340469862738669863241236419253,43486615319706200879726026239840952,43812025250645402905723453286257340,272548555347182807991558560534470643188870450303003555389649277107458903547289440747950781,274537848292821954560180089527057926549272274906192946259411133015031541535339574250083006,45110475893359959425771834543510209,45434994447018386152554990564086466,417491071888430053462724,50950777357238407877,142263740544918568964806,49617549139278893767,138791064264,138791326409,138792374986,138790015691,138790277836,138790802125,138791981774,138792112847,138792243920,138793685714,41944676733798531495709248820712147,41944914447302065171209562179834580,139867362005,139865789143,139866051288,139866313433,42269195287456958222492404841288410,145238495963,145237447388,145239020253,145238233823,145238627040,145238758113,145239282402,145240068835,269067292692314298846146352926187445092166657646506695883899510850732525295782825767113444,269067292692314301496470884797442897308167257247422121367566029269206787068201707119219429,146312172263,146312958696,44218049870799285927118155486925545,18701067747328332522,23349270749159035627,3022672419835249985921553133,140937827055,140939399920,140940448497,42593713841115384949275560861864690,142011306739,142013141748,42918232394773811676058716882440949,42918707850803954107855503203832566,143086883575,143085048568,143087014650,143087538939,43242988661935772078342186262139644,144160035581,144158790398,144160363264,147384472321,147385389826,147386438403,147384996612,147385914117,148457952007,148461097736,148458738441,275035171529231738552010939903949295173372131456074868493185078573450439259933226273510154,44867086978116139380684467528078091,149531955980,149531693837,149534315278,150606156559,150605697808,150606615313,150605435666,150606222099,150605566740,279013757420510031689253997889123861894175780662453650232708790388595715236033493277774613,279013757420510034339578529760379314110176380263369075716375308807069977008452374629880598,20034295965824783127,1073008986562777813153066062419545577891318328169574314644101622206491135644440,27313001374957048601,36537499319772713754,41864200768830801872999792976761627,42269848960903835281478738002481948,42594367514562262008261894023058205,43243404621879115461828206064210718,43567923175537542188611362084786975,159518069715737120298897820064782914336,167493437809288859307717168816780907297,43163225779453746131677400647471906,43487744333112172858460556668048163,151546758262610803721964586652033749796,41946301012693421259463800241984293,152875986278205178075109740564115034918,43811946032154885476094455557788455,44542112777886345611356556604085032,43893095480028267547037878207058729,44217831937731452542039522345358122,159525209876696388606557190382930498347,43812342201985809133755960339600172,19148456740462739700920826275926829,159526507950930367488157768059916391214,45435014256477161523720047385776943,162185288936490540856786329507153974064,25979773156997534513,29294747940331787058,33871042882779812659,35204271100739326772,25963197756440607443559670334100277,200934009304173530858561944325090902692680107298337162334886454873603792173604501559087926,26936753373896771997326899487871799,36672854840490146402280107889759032,26936753365434291260024493385880377,40242806545342526425211840545428282,37159692081219339868212979138925371,3169281252668908119266956415804,3169281252668872081673844429629,2852329912262680086762054226750,2733434475017242671953838478143,4417277155666058993050818908992,3723878398533908730527935632193,3723878398533872701730916668226,3723878398533908756916214698819,3723869935610413541557664486212,3763492480381300689683561190213,3723878398533908756920510714694,2614577723545570838075144278855,2674044787859293618926168249160,4753961791930654664802058638153,4753999269073784576075503768394,3941850147122770305940413682507,3307908780684068547398021354316,3307889435804919377075756274509,3307908780684086572792720855886,4991683760158784831759117456207,4991683760158820860556136420176,3723878398533908756920509666129,3248480404358026903089242706770,3248480404358026903088705835859,3347527697054273456135469601620,5031297842006212819711761978197,2911700261182596077374702555990,4991683760158820886948710454104,4991683760158820886944415486809,3565412400770423373424913290074,4575694797429831507103957062491,3288099321908733349558586053468,3288099321908679299764377228125,3684259481425906158219733635934,4753999269073820613670764811103,4753999269073820613670763238240,4575714142308998702820921643873,4575714142308998702819847902050,4753999269073820613668615754595,4892646137688395506226247963492,4833217762395335503453115126629,4971874301383395579727426818919,3446574990340905884941785371496,4892646137836059539611008308073,4714380351523042100809141457770,4734189810298395324043813131115,4595523598870706597417238139756,3684259480983130226464554357613,3169281252668908119269104423790,3307908780684086572791647114095,3307908780684086572792722690928,2674006099871630507778622296945,3248480404358026903089244672882,3248461060364195340917863093107,3248480403177309174984658391924,3248480404357900795702069695349,4496476307207441694694159094646,4476647504438383016675817689975,4476666848432160535651939324792,281816538773338265745710202053815702393,3307929330356966659838521578362,41216391921713714539212265485669243,26936277996459205673996728802874236,26936278003712760627722096963097469,30506011848043778176238358955201406,40891843652658051479112226904380287,40891873368057206489992163032306560,69453588502785780634054556353719301329748857252790391773944664963156819722686900334244095692775035777,1287202962678927056298359362745851655836206944544625538,265862475865004575045682733644121641860,30506011848043777960030392737829765,30506011848043777960030395153748870,26611551472501989533895802172478343,26611551472501989515868194491077512,2700641055006952262450662987711360116724617,38944771949623418457329287430149003,2308633109533045621389528261846635585475468,285803330275256584802972368094839116685,2874789851868243486443135362184751184417678,26936753373896771997313699174060944,9927211731229301422550642634638369432579268608871228713385480538964462389592092625310865769005810581329154965,25513157721147634890832986995585722050992880147189117816738715,7602057936872654852432700430013319804888357645171176870815,30506011840787713996911619969029024,265863855375867962913309200399693517729,372203474579307724337596985681841820579,5531221893601067047596593882825090231511880613,4660951429794490644767015569801537035462319542943590082020625681956298779501903180925756238496172958920643494,12163171762660447947238513916862617852124649401321390511016,38944762012251852933385782236812201,329669314529127008725412001644814013354,3114405128403832712753000328021233302698056496500839650219,38944762046103104066194100110496685,212690516020836410021178806148493480878,353584951541336113086410922290035364784,38944762012252295673273344550507442,30506011840787713996916018015605683,26611719851689850257485671195481012,568963797014812966810269580291010455657170745426461777598766974165313574060582040261637402461129085948853,2874788520043643710325391624171279861748662,272548555362027716455056954241426286319005048814531659567010682427163283300256641761842103,27098557110553816461373319267161017,1017796326450756385323303527610906519970856638473638844,329669314529127012119054462652943700926,329669314529127012119036443856387707839,25962752094399687247816819930993600,25962752094399687247816819124769729,25962752094407951443202838046872514,106066052055253374378616006709090222466923001871917217854329796,4575694797429831498292829459397,253903155390880393487528392235268412358,212686865177201814554580206593533055943,220661827315512460072524664324437185480,25962752094399687139712835882324937,30830530399283615249887734573470666,8478221255269237004259180073560145322849823573595598419983489661420149949145578966873988895511501,25962752021863695313050305719440334,372204367015233805325378681560091399120,38944762046106646003185838929744849,26611551471292768566371595600466899,25962752096817538851017283140588500,10544838505996790878585371873455051089480949450164382471125,281815159004980933183323050757386933206,26936109645077081523396694264648663,26611551471292768566375994720818136,26611383109028836191610010159289306,279013757420510031689253997889123861894175780974685864406690443894047109287503838227895260,61873882743110768079272927116355900239228074247995471080002526,22068687921332918247471179847046111,204715715834672574343773432228915319776,265862475865002155865607695309296112609,3288099320875715681430851163106,34238985495089327422093531833013219,275035171529231738552010939903949295173372131768307082667166732078901833311403571223630821,281815159004974888111430989679873496038,25962752021863400093087530986476519,4991680133381362016668612301801,27748455804794756830026510030836715,69453588592433269111480346104589442104687115036766956819604289758234199336741248014404524217659200493,1481023850745019875295676635358312045745134,3114405128404368115794575498863585692045426701708126655472,1644360053834124851057981014944960557257713,40891873368057206490011954241606642,353595011675925481313622101479824364531,2989205819554688886890185199009368741319668,30506011840789780032247875438810101,41216391921713714629284258033079286,265862475865004574750534828465038267384,25962752021863252519134941309998074,212690516020836418285482280756957942779,34401432955729326045929113350575101,107672989922922411041648061998231854971546395538435373911118847]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 84624018542861880694050949156563940902511713837432302980771297219793370408332923586414957995428483975604168324840656388945294819074845270770181742828762664229529303458360352234375890992351460462466220630295013842446638537905443056973656150950474663838170637513381983596837147293024650591310015915137876594926712322341913034685424451402821575451926056927295434763207251247900344411563734694510774262576119568747524974856361975973796225442831394744619268036962571036673471467006409639582861063078937775905598709367565721504748728397670519890657917781595487352838064074449553461845828244103989665389778782077004227548280787372768048546033508671640997063377261401509882514674872868949595768076484786054935300018279780831782413637353097780770226221460065790079513554564440694743373611342638660646612496972451657496650936180569923410991708933693285901530345769412731883506075645820056888983557720285487717582270918762944758591900686844873591863749152048681220916972103385880709614771648542906550875035228445749257253374829808573988386880985505933662288892245319982168662254693737096457332824029110629156846109147633751884979727990397506737351703810971723830158910509788526082910666614925508614292732958143125874807257323131875832399755192339829569705833385743115700222955835304774787441475138600557152495854686156341884674551274331961393278725787575499379426044366679873010073766814574120351002593585691644381628012649980593462891501418226474450626477065198324027857255978809799014430311489399471080250970853736632334798070057006343357916063650476743228495386312722661432140132873345955123964680660147203714143103319651403596075117672470181417957554398542029927936259286721241390183387877624845660602718517162095545590336237271467488511830581985041469649584485896420968667226777749493272830666105579908272057550942247929517439048440908948870581946606219060761166851937559871548996371929561561313172306269128098094466630262670411009550442165935022443523303937488088615796895851789852360124539653202448195385831622467783289166149106990577896345650250984181189830812248307389438093493198418656252077220161750159123743895158032441031250554039022274504275905201608631577646177953312046971756341923949971764831481721940757039994828833221185566008889550415828085344276491041415237068857972986142177206352262569706616838620246141148379962913690193282907301854547545118374046248004615471301797738990465269063606176862182444679253759610644316095485332093668192467709840430454363871503772248817476340419491625587738772065314129743076469850349574712296556829856534694364857857433125373860346354808298964904743624975419044743168773298238553924329976496325807709733871403652845291821122737848720546130222404018117376468726916177322414972288717264736381847961015794824047502448741530639671243395494216392365989164636151251275011208187905701661040944061086760775355094277258946988242801275027234760738285835432654961654369423671700123343876721849564656654117741387303178504645729087945341307434723756294735444656453295575970166061051112419093674469355897350555493969375678810526519696747075405830755784869073778974380096625280711930161008865728701776489596547759713480393006760462424415926935893753433142054664396295663308959943164491547638966636115988438332340749247390768821697593739730646405639874374360069030934136915414255515741358588448357505437711136894461413450697087278227910695812180413103320609585606848376840050098920318581803419091472020600234223985634362970762994330239497039267719270508193557489573956214940319832822640640070748143286329004117855883256200475958948104361665623780247182523658091755646709187107885047678174386187705202873293789887533432792447560595983858776564371766335163226482806728948495122229691263921353338711824544891391185182110528125445138344977735479223437140174009582110122195852506850634492031474270471807968696920344370240405694367075214473562440188879976851331204369487462670813864247843025175024978775136192977007438682909595404562555434386654176295976733518801688073102644703327129028197912741822934654916505884518806857310280540170704189758507217933916422552382313359201330690932152577611919609658110183975004296577687869473920322703567076458928539070054847605599412048998162860871906509276733282369295298080818177691844814870174707514362334772496069028718966403307572432853457434539547695951866953120104996653632917466809652060387439267005306908420698643135103392737162423173202)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3248480404210543035688134415361,180786690857339584945564070951157765122,927979741990246994051872657329476851238452351249617923,22068687851214777970012093631697924,3248480403915305045320213468168,348928272010818129802198241841128772618,200727545010089187232423986059018802187,4991683760158784796566153303052,329669314529127008725411999445253886990,40891873363221060687834253123818515,3049094187148236516265884678856758157972500,253903155380974455616898176337311634453,30830520495764334128664042811560982,40891843652659379770786331343197207,329669314647975300667699457731209991194,329669071219445975590522201567422583835,204715715527663444600999124053932512286,11330096293040006539402480719477573655202960415,11330145297688932790088040097540943955692164129,38944762012252443247225932884710434,3248480404358008888690196354084,33330795725536205076097340199140870582637976910754615541027450151199105684327097603113,271182714529760371142984030935738749995,26611551472501694385977413647635501,269076216849793565614023116585962596177780921931438748587013508095647865699225930443428910,138253991962742876746046859520825103408,273045878583592591983389410911362011812970307165117691797404876171329195323353437721498674,225985959905795665316196373805097718838,43243127347496064133614159702168631,4660951425145815071275825940190220763382145916937584073613603243038473914036385637023639722095416951700886584,279013757420510034339578529760379314119155480858474273583000824808604455770118797835801658,4282233123276535247531950838859133605558686779,41297402677987046171928926058320957,236968727547448260767086522290024252662352056466834517009813836866,289791500574969112473386983034631885892,30173958775672046240079887359151446205117239846275749141343577116831538992160259183690,180786690877151461277913056608269046864,25962128096455789640779783964759126,285803329829580036330057194135986017368,25962752096817538851017280993006688,200727545634048443732645679314963469411,181245383063859461870383145730450198027520330601574,25962752096817538850997489246409832,157129178440825475785569305188822543174088672089194,30506011840789780536655439535543403,180786690857339584946068513695331816558,522114764616339726030059188271530361231674677779144310439844875079950096447852112063110787073042484950736461114905715,1644360053834293268931615558167771929416821,27098557110553816461373319265326199,329669314529127012710359081528814212216,3723877189608053087101741962362,30830530399283615249872344632398973,2700651024622568841397317967286723029668990,26936109645077081469344695127151744,289791500624483086086589599843102626947,25962742186043669632272908510729352,353584951561122601090581810463697343626,25962752089563983933305310782461067,25963197680277837977869680838186125,30505942512518736502702754286441619,26611551472501694331934220267066519,289786957275600183955413381805773591707,34400789148326948323533843489592477,3288119872614595078127415235746,350936555684355638941192705867319153828,7780116269235571109874057114289575718154479767872880306191174310630179417359809166117053329387021729252250792,27098557110553226165562959485932713,26936099727048771907200412662764715,25962742190879372856668437665584302,354245183993957794326849152608494523568,180789044280397931634582743388680098994,206045106109574001941288112178397484211,25962752096817538760938691644265653,34059296560120853477692138414199690172628879475399167861496879804851194791279050790073,212690516010925636152086164764332397756,3307908780684068547398826661054,40891873368057206742191543141799104,30830520495764333570149508827223233,2308629782568744379888528690664498496017603,568964344695393728546751312845117785450155107890120436477015366591574281730138478443795715136479452107972,281816538684202956582497904731738084549,34401432877147376757435356195067081,354245183993957793293813470082250151115,34401432955729326045929121403638996,26611551472500956462171267321205973,167502038204720104756529083238304879834,25962752021862366931282220647486686,24989711445502495691963888894612703,2308629782568754283408842757536114598483168,30506011848043777960030392468411617,28315135193648142646317009315632354,38944762012252738467188707616101603,22068687851210498055109441380160742,3723877190198438969444136555751,181245383063859461870531700954049100557894309811432,289788985556178259666092283984592114923,271179956122054274515806374113321948397,25151990531790484444603100012156142,8478221252781467362555487836147375650604108551366014620842854609760353970054553263457531212502257,40891873363218994328232227413595386,4991683760158820860555331114236,38944762031595994230822947792098557,2308629781919647840565619933301245562066174,154929522061197964722051639129158319831460158379263,281815158975264327168581900466495165697,3724005336778040008700063388930,40242836246230291289558373325346053,3169272790188170816862733473031,289792230989302851790598324310127547656,2177923469780758495919401224712934495098123,271180036964461581656105927390750479629,281811021314183953288591506789509633294,4277353774342960467222728006459376275728161039111182140273026525883300286193050462851862237438418200500426128489842480403,34401264523347253393620483181909272,5427436227722929297368504276249,5387822154583283352093532558618,281815158975264327168581929058360890652,281815889647095639286250416464123401501,329669314529127012267511122962165536030,329669314529127012267511116365095769375,4991680133381109799686920508705,25962742190879372838667234101859618,271180036964461581656322212317681587491,271180767418438420582623331999615292708,3050580465614582504431130121510,281815889647099267244372945263656178983,69453588572062412753518510996686907333734361343061233939820543726803474906827824033694398536660456744,30506011840787713996911622384948523,265865153450081387399248813215248291118,568963797582306763291770887605380783483705953431254137981420820381083735107528435599712440277066484978993,265862475835275876673440246468148991283,33103002145452433817909320525550901,3169280052597579674625787073851,40242806545342525866765486751487293,212690516010925636151978058582066206014,2341300881452504015382672551962631566988607,4660951429794123497547800704162227432289681587487226233230013922999180079393254375667277015736155279449298240,4753995645838190659735691203910,2308641080357651632479820136886931633214791,25962762000337853134059480454010184,4753999269073820598275452966218,30506011848043777960030401059362125,204715716399240931513455381269547980117,679723090070436844640151381270371796290626942628770599613308613241600563152338479355676270873457586432746430446081371,42269383506330724808859309045880156,271180037271470711399096520520044909918,271180037271470711399096540311254209887,200727545178482882498184913062997464416,271182714648602611815201425556213863777,271182714549567408672370972777689912680,27422946905149826026989546490664298,19148456740462739592814643741037931,21905774902143333542426947486848364,21905774882800077508576728058008941,203386325559850936588259100740848555374,23853094207694261821410492064830831,23853123972658047144816119916893552,23853123972656866553195402505590129,21905457970150020451226353882207602,36835133924361464071286379633546611,25963197755239945819331059543709047,3169277634155644652601455580536,25963197755239945819309065552827769,5159836853209985630387390551418,3723877189607836879129082041723,32453915507237153225034192329905532,30994037522091017821621812698256765,5268813058533514346204580943230,5308427139790646515001352918399,5199430377267353556949168985472,5110298694438806177156432041345,5546266388730122256313482352002,5348137943378281918468561474947,5120262671966055852052971722117,5358043881839388128300522247558,5437269626206829298261298419079,5397684562711358952885683885448,5159816296010221388152397010313,5318272621038750063339484910986,5278658539781617894542712935819,4991680133381109799695511459212,2693952182761000181303219721614,24502874146737336648951355551454607,25962752094399687139728229582411152,3723877190198438927662693782930,265862475855098636879760462186579236243,265863855375866753692341680591165986196,20445896999212123640973902074779029,19472222495993072064118043697124758,19473292221276414624823875779171735,19798008903380192975681924988671384,14766743130394210930581780074468761,14766762939852691171928631875409306,265862475855098636584612557007495861659,8478221255269358650807305620265426847850620587686906581533481207161760660913185597530784025449884,30506011848043777959997407119578525,180786690887050145741343654714395563422,180786690877146625427060645501893744031,69453588502791749302189650441164131219587153107659354536180803780416991825454075683597096091546719649,18724296300863455877280511752587996945271224918181593346378916012664792428633704767874379789112738,12163153803728328577565910284213934884717501319787528328611,1676260544721728072397509576487847205041532556463740324,1211817838284826833807451493486129081111915734960020516409629714921330237334713296255891472162439281513894,1287211731689061386545984753071077159515751818330379687,69453588592433269232978687593359752631076149026795531503401436056720987223827267484754982418513302952,32887310717063413337113088666322112093838343509418,116932263533857536659232071598319016421005533418923,1256566253950250948898005646775728869335503902278014019057439004312345137460238934946194820239244327916972,13731926382360396385415947527518626607452636124319827105197,395349481742771762104402976893283377741083075187378708932482455927382064141744,384493973376773368783443197048718886379839014124974906053783307426640208238001,55635704398676391728562,330041766593454182076880307,27422946905149825990960749471700404,26773830569670458164952863059580342,3169280052007283877461758481848,3169281252668782003083959244217,2024940095818003973222092719550980174127681127068165487693877710276403858018086997443761149371,10073995642652665999296721115037297076498978606484202327326740795407311201426044863945464898204679268038088124,3114399134420688803989714058994491590768832532048722892221,1604372926958157698836743419768482128931013011853153726,26611363294734209913816903898600897,42269383506331905562609613042521538,43242939167307185580800907216590276,38944762041267400859782167568881094,25962752096817538832985289760183752,329669314529129429675545782333893776842,388070205934956382462776781,25962128096456084878763556424652238,33103021952493062383989320865027536,26611551472500956498200064340235729,30506011840789337598651277476894163,29207858387111308239065901912298964,281815159450642974103518793608595772885,26611551490636024402067829469484502,1256644727343960665398336380567535683517589793349878625958338420517993649032509794645128840830989863491031,43242770778445114142980012639426008,329669314529127011234061102679575762394,30506011840787713942842038577436123,271180036964461581656322210144965105117,30506011848043777960028198278010334,180786690887057399443330880924664698335,3723878398533908756912188167649,30506011845625926572969730588186083,2308595886605814757216916190020372488525284,2703749302401941072917420938726,10397712945570617615945725303490012755056937134997428770279,81323424934407590290721140022007959937713980414177522234553212281777897311406445470001753848365259014036064572906,1644360053834293267727412465343777556862446,40891873368057206489985558176896495,329669071219445976476470443409854174704,65887010150625506511631089732596156705984235308453672570164723,2896563935017990779398043879188531699062260,37159692092101738279995128829875701,4714380351523042100796253967862,4595523598870706588606110537207,36672844918835354475021980060259832,36672854840489556052283616873846265,36672854840491326993900825030858234,1034939117771086275974662655020072647609368078563430418014056268950401213692673984376637658619,43811549880461391500070068442011132,329669071140214186889401145589270844925,329668746621658110020739245842059761150,17841728733532815210158673912970048354671629823]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1044177996643627451794109999900131696336396048565577464267707479272915201313101956548589534897994290619220455185396771322646884441719689188347966344964164580973848223239196637849480962423477997428871351577191362971597876070683423163229934780790446562500906785770997102147714338615445924478469672530484919746441724959338675330639719784266646226440663978054200789896042481952931537586211515306600760933714084612547632509361762831109503166644132078787449557325550015953775891626916157788003213300964064405832001207879192498904912314524383891512802575863023327862434384377438546182783890878959423043075824040955426320280310041336434018164450930945675736766538493479859308379598891808462163688599365341133610143856002121898541848056195389740555752021894561729736561363367580720023125800160899112720764248166180316733732173091830482141828891327327557035319456390312095963875931307233058634534933672206299457166946451351936684276212956568542266295107553046484466791019653237296378153691794855695724326893857439011215870789263323992496974337954627071849102297575675796571943408034273638536095981858213411993305238566624119997891727869229762754231969833604774141990370960382496398517727274904562590544228576872119052527670499461941847085030610439986240551382762558459760493426907164354241921999908930273804665282121237608890723340425519151566721932496102109553634940530589152881159581056304522834903146438391879075666870898453588881885162808286271096708335398499861600039083841861908535713733714513353833635424396754908679821463299368326518947757246955154179858063187670812902757448039226186901822160456421511552856555096361060366768993687706014275233067947694150912740781409982094966310664846484798399895479091993042838129941758491094802154314077879581005185713641026349258943876715787972101048013128508145827501331773156837148297455838497754383456075021639818646233938143468450991822472921962892059419677746143921288356054951197774751310874957210396597086777514688096877562555258391380157165654382704550540330633410527466177123373930915027755213671166525066858695841063631451673134517147575576621443053853924246296432811461584615301007139868205571683702390455424304474226903822773671264463887624633935886129058904691251755094939702136166985752279723438695476821515876274319117233631486907813237732954410776974845175670727949738557134291099574633790814470908047902026971164839079929116163268961368139034810268805498811343412585294826310539447177725999821077421594791709368921175989940807692242576621974031611338866616719158364715628350999085857785386891574607545032108526985029347913313152753729264629016900807096221026217530103513521563915332338192321355584766135819069048438943961471085213156362741410417284295776336000320819710952602547773030124061161559281481926689513566547500162024491672076095016026924309852414963753938124048346012137177172862392236998163478029159284846706468506612831399794036780302109648943441457056637262420431963632109972484719363365576332503034244095344880531864515498146389708187617565522497635603266857262962092100643009654697155172405610844937232636593390313812609943524963631836049459151620212525225630011985110256251494377436864988261436794288023914544930483411486255802043006907501070572114978932307849125158856331397498429296799266022014148649729356803547695733830701558587943965154739004624056140188095561858542926308331113772915229743020294636330679828389036082631074719938745472597627889977573550947539516779240824361055233601371529074204519262725247157151954064709726427622552969551577159797158547939826711636650066092390251991936371182109292637596256969792836631705810834726139018516764515421169802433164931011806693743971633890408117226860803789103260781416478901827729631096650558070767053206660687035943472360233432983375343724829334484391687256729305881748765299296426100233844303572554074922412391793714432191201974674940075723623612138295574230754273643307068679010511568225232988595317121614709958092442518355817571533911102991604590852831079684994068131687230260733337302240078734026249793782812716753680500818741699062933725500836644775049455881360261685)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2177945402042579981707936028535229224818176,102286267905,281815159004974887521045105129060308486,25962752089563983915312908680467975,3288119873500074831258585699853,350923493198474048044319940170211464726,2308597880447788622713950763157472522016279,271179955834848555524960163888471217688,2700641055169211539279876315016958179710489,1644360053834293268934271925358578165552666,40242806535668758018520627474339361,30506011848043777960028193713591842,353584464634741726735062828236680893989,38944762046103104012139896580642342,329669071140206931710863664183571387943,271180036964486970131641859677476361768,42594090240179210680047847661016618,285803329829580036327895253007712359980,220660528963983539463875852525872780845,32454083870705731396463146419361327,22149460978615287249293143823652400,33103358707245695955364507380618801,2814900152450046574232880324222248418612786,25962742118342052648240021454493237,348928596598719402675954264545849153079,301056916859746096622605881,11062487351322253089309488979098320861083539002,26611551472500808888218682208196156,69453655358318461753980967908588850117693126931759018704074081453448467035243533083992033567238952509,73348596419527750456897,38944762012252443301271327436412482,38944762012252443229207136328717891,3049090863753708684814371241263970011649604,329669314529127012709926804134576002629,40288013329350044784198,30506011848043778176170189234280010,44715231907040337172043,30506011848044368562052540487341644,190364379786527528689797573576860951731489330009679,38944762031595994212790944479876691,102820976212,364893450779142356662701667380802688598,1229731421720799697986071131023131256685767497357683160321282049423164395540349156762417624006122309162583,904032306555553959090758058844574930838964656335492696,11330145295695090796410666288185233365271647833,18824324433768419273541641257096794,42269215117471162128203851665413723,850780496270947030184693009000118460968403774504092543313112045150,37970849813664483375029323817424480,271180037251692689122488069902327092833,4753999269073784573876480513634,38944762041267400769710189517477475,383606354377963255383750116880430144176175013251572288868449192698727799461478,3248480404210434936088977512040,33270087324466273981323610783416409961087643027859321396577587685105132756836262778473,33102714914348066614887370856306285,22068687843956943137421666868926064,204715715834702797636837746145348458097,3179183572912907672899575453302,47371563053654512604791,33103031826998123888513881238902394,30506011848043778176200983613019771,212690516020836410021160769756261553788,34401353679209778997006357381781119,114098476672,25962742190887637160160638316091013,212696925777254228999785128522730083976,348932491296809660466281005539713422986,33103031852386599208192030580414092,200727545178449033017939542416699201167,37930847780401145714321,37930559327922571187858,47375868976515513849492,253903155390880393487114028084201232025,8478221252781467362555487836147375650604108551366014977703778447086939373364771569301489930639002,200723731917054684432660171225414702747,353584464723875827563219733036420634269,2703769857682865580741826778783,330047521977629370054973090,138253748573827632040485981406441772709,34400759436557670040780546606634662,40242836246231619833434049112184487,3248457433439234608620227499689,3723874771756449818464516478636,3723877189608053087095567914669,34888131550802225155689387042215599,25962722379003040994113323095037616,1229689317044145828315423155602288055230379744265963063113111457566403629317107020116022631666203579651761,1481069051069654847481852208435033685628594,153389435296661492785401079928677840495056628696046633185722523813737682519952659570267088221219854004,23773378450699958707557758138436855767389804213,380175675588462988768275641928414807704264011692480182,7780116269235571109875053642796993382139699294619404530040013401602090115774597318239494754980582778406704824,82974010018363872636737229158980917341186277067431283343362856633879780889195645177637286959420069039607503034041,435153012418099204281255502990019846065644632416192652821046000430102202455738,370019962222108844355496823922632897898180266041769835548851109425651067033275,2060145019929749903983484868284,30173958775669395524572841672439742655290596285990199020234165806419714727316287919805,5278679097571677947133996209854,181448059778641439907432735099429426879,150108559209490457315186592215072306116526680291097287053565970930046585703344876372570523475803117248,714004610300192644084115364522062206384678877861575,11419359161535729140109969975728502133705283273,204715715834671364975213941032007898826,220665883629064880959728941110247462604,220660610093621954070521570096199374541,350926333013140101358080030046031255246,26611719850481367213785215750379215,11419359166854344964533646812591628272311932628,13731926382360396385415947527508707368446312877937839838933,4753999269073694486477883217622,36663613475681846271812945831373013539505639246025000904132392460279191256,980554908393378670689491457755,221991379800125964548475226141070137052,140912772126152476445967750501308438238,167499928180405556846685500115184260832,43811946043037579180002533047441122,140912934385429305659331146477365237477,271179956122050645967460099145922778856,82523053139768464255079739287500540260802381341410537509881986432491572666041758263482239224170344075914652686062,38944732321035051327637748905187056,167497494330895010509609956180260984562,329669071140206931710287196826682005236,167497494320987862975146212324514633461,40323936174083364916466161992636150,696981374021346674534600306441713573304056,10750222463390606581666017180932808565182437117,1643407448791669606918922571700178785267458449309341438,26936109643868155649730065952446207,149835219630719118231095323737756187874364487657123000786709529082715248742873668073572621369134716677,25151990502776707549752960349837064,136925250427841938644420574668698064650,25962742186043669560208717403035403,341258444614200913996833975057638725687079334980982540,26936109643867417779956117622101774,19554471407518985271453898510112528,1377625206665916067359056995667181249959697,279013757435354942803508294134349172137899365214554660566813702618160077331804414832711443,3763488853012987520906568308501,12947516102489722038195878557497791462689294171859293902614,18824324424095979590810715439765275,66690969631197032296141588486259545276733544048763995127125792,37159741609703309695206124794844961,227315350190570389196951915093632980771,1069699889406013868998261839654,200727545178449032575235703445299697447,1486409877147907927196495103754901710280489,38944762046103104174287089580906282,285803573664154903513878810671579600684,2204199261735438738862833271295853095331759812862528003944619985571090870960302502567296276269,83086567264701361609020360454845110065,1372162074978206872122237439665054342190899,4753995642296361760984998614836,150108559209490457315186592215072306116526680291097287053565954593834192879194103506815023733520176950,23853153683217809402322000084571959,2911754666534079754208972740408,212690516010925636151960039780141012793,159526183283815438914518523382678689595,271180037271496099726842235054797363005,30587131580520512534162464670553918,8478221255269358650807305620265426847850620587686906804562711263950932137932024298890032250787647,30173958775669395335853214600552631406525173158667851520241880725495461079462685611840,18956123469228625498762482120811265660186367810,30902459610254043575673522468051059744062473155434422606721463331446617407941858727748,1113570717251024817352040514649309131933785666025330501,38944762046103104174284890556077894,4040897443360881755720910542665,34400709911701510600104263862720330,353595012795028115630153512276848645964,1644403253825741499600943934173685129615181,3288099321908715335158465959759,41216362206317806371462094016386896,26936109663210968817620531005495121,12947516120026046677077149256520357755266402762425876420434,21905626349338176376777806958401363,23853213104339695100575195242534740,2221506862812938601570791544826171772114773,329669314647975300667681436734557001559,30506011840789780032247877854730072,38182514128554954197144275024069766407707055627714349565444483653943819903481390914104858646717606992226790152027,25962742118342347886217193354467165,212690516020836410021160787351937488734,447606166437992490392351740450328299844841674001001433064397707105,229802647553952258006921391765780194023168150254338148693279292792803257751424,289791906777763158809924318839562704772,45434875596309772331040014178817925,220665883638968400831200044745595852679,30830500683885788242436133570353034,3307908780684068553995091122059,204715715527662235232439632857025091468,26611620815279847840943702855423888,354246563187936337726579457820912326545,3248480403915251002112605722514,1213337482574079236050416886912039377805979827977821617514705496151961,3248459852176353591022632310683,38944732330706457938608985564256159,38944762046103104012137697557387170,2177945404801116462586411520497713007826852,356905019179506169472387071941473015718,333656836316633305817552518644018419623,30830530399282434243902862874023849,4753999269073784576075235334058,11476547906549450484052435145664740019054381520248510355372,19472222506878865271443247440500657,380176407275727795746611374063621244163412610817038258,356243407552692432836389369606797596596,25513157709174282682218376104739414928141933905928956340705208,22068687851214777970012095779477434,568963797014870003817849846214626558030047109001169930861035552128718630900354688832923330642205432256443,271180767438241831334551460740636350396,30506011840787713978870835596466109,3248480404210452950499029424063,26936109645077081469346901666437056,1306841156947233421820789362944515163822017,281815158975264327168581900465689860034,210883752664033180702717980628886711596973309795479040556078827555839285457341309742880709,69453588572058931065882588422005198389279695231718355679952770902536389265720125886226105756466714566,1017796326450663813898155357799849828476367701811501001,26936753373896624423361110571653067,27098319412768532356438579984406477,26936753373896624423361109497649103,26936753373896624423361113792878545,180786690857339584946068513693184006098,167499604147192101635728553459038296020,44945903644966468406768773568964820125790593193941,546342266106686852926139896741452296699574282502429909944908453850,1592496034794521382681532068631805948381381938056861659,1383003664255448561511985237838963123902946215083481054,356242920626311558480870442357241288672,10005052872147934813984145704727426662165357037036040361954,329668746621658108986784820195738785763,20446095137324601907096166590584805,3307929331389984325761059297256,26936109630568790988305223232165865,22068687848796336359231651895089130,6179767401229437440300570604849128344840414940437714835439,50624237562424110564796753123877885697073172848681127769282547,265863855068857623359001335084450584567,265863855385767855564563582384811284472,3397335082317654082270204936358299469561731220035280192925792312530939,40891873363218994328232226607896572,80353081980354033823563724209772039095182944654023687808751615]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 371748182923662031695656985459203320975294836097452059464301952107074614504166187435738389260315420173271782073845609031088898249761239696161640398523017102690886972425901122859404618854203915330966757981440421770505342993153547809015192347484860727325403264489521179401252971172883668097377706646261945976518225520535225663869069224269617040711864510170962451701821110166411515070576415464210472283247187648681480050448542241664953121819951522431789895221788875657152835625269720678429060827358649538190097143616880020849384799130380914969029892654418832858128284291804094731385659255984085666114456694180241659711555465470689801504074607500156699022970634642190548600351180682687749242115592199934540003718397459088998766236074645011358661820730520671548272102346269785648114001480800803398699656908649471796569108949155043306355815016966136762482518006133699471309577809711177695706860667450404127133593713071479964237208422705302772245857900769868075332856206880099113827356487296635056607269761412027486277775824564463217848447184598143479914284387341018497493740095439239088666287343056248306231768834667888583233168578389160536671523475062717813364627714357279500588536054729066844957485272862308588145198991421865212084319877345533057159590716248091829767978781232786039989591465175241597282156340423647046261888229540578769667841795754629261929740241004357484542177007887743170891634121762489210467039983142202732033608642485806544391628086198505616299652767305044145792170085516798093936871440343443840827541356062881554098003982997738903417687361019509763792107888969217633802652383870427524228067028507068619203741061338256189643553384148274756524685212407143833229904670384459799463684540643284498307581618157927481232079151499143763060173057863973455744914352286491479627837556415260678516516797603627488024578156393616760350910682281897100608729793886383772581100766070361359563235881881547479754700653933720279930026164010158562800026958635256696688712760851151614812636424942188699664243966686902409947599956203182530712417126140495788278180990584845872330138916292399893635787242764522512980091766810950694589606275369452203904237084697939316833085344505725913580638814022393105871093571896175812013500256924266898935724760050244053857111365054967492281675225657587594169398374909793482781559189138980009550409843589708084825933095841396540835575541104735429986700713853531973550528637471980464423251618045345206074854696226020503137472383843010052963454051731054109375286699368682921644309468153839006519346093250863621732696364325615932967069094032123048110523364850696840836917389491863020552896665499045232966290280998990304017401140319275884941647032317084156131361257821821604019381261948169539603941393229385318980048224377017839126877331405699613793149322485743429036033881617761402793351819548394827715787044795777336635126820500075977853801263718302243821555984193184165949804798731697525804582426161197014031271536649070131252842963822928055910567777050661615970927003820496038743047929588557762748372021533829053826957557833546696785879860646453654926317470043624657844658178841867364886815823525368292615972629998755894639219773211017430238284515705888029390390228114450263777299840995185770918659825724615951958931518055179536183338008720074470220072599805121473971824669050468280775411589322248226695731131027845885922735916002605881758016091449238356726251937439431319472071951765588926274841047072437133694996312114437467310320930612904254657991871919538111218537097289932132657619613989032167969658705434073767259111252452250483762851969637951050574819284742054540739966173401396675162673555117506246355332523976964911578514659027532060231197382203919674499462540151641058613363185104788871798860785642284895012152807537452610705829236448278587737173446023494562334291204845494946281721896743635730202204036006868901706388168315826668418575202063712930477030861136384397700393290525587359339519177447971924)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [175401428183101427229613827673078337083423846733839,12163081962518817783158759987986129997195563074266295965741,220660610341229306806854892787683694641,1867721901118164887817295332617846398349041496415825497847360422079592024196585523,116933601937926906882782451130246118097861403416632,25963197755239946611986586878253116,43486684641930401233451228752943166,63734712477577251619282687818365026828840257121206566518213076603820264354267024468961929064683750962483543939237,40891873363220617479585525315311794,279013757420510031689253997889123861894175780974685864406690443894047109287503838227896500,13732668690003615902810059699139143446690659744077180901559,289791500535351403258168309819045746873,26611551471292030678585439728965818,353584464723875827563219691251489118395,121319354978374359577964099074269142554329829447869,8386827329246926990115176850288596221169148675954168666302,2236791837356790513527926054185877600771852756296644131206334912147387184931302201108878235841,8478225339785099284374141140134929057563711182294843886560514245013266928290649925885685892978882,1677031148742571843706129654745170036005059,7549614500735505621528542875798604100841877822919458419154093358880965,38182532481023098128985856162533327753822800075006317708472698923161841347683005528746052056145609296223309928653,5268819102129108300886286178510,927979741990263327605484862375723093219609076123769039,281816538654496022417107622021683222737,69453588523166586067561677801461672104873431543518590988369792347284949478660752508271195378020686035,4697654129618955447796062755141564174647138766043840300219069142645294130631400834677577481329332146436938120,271180767418438420582623332003373390301,101234144355999205718069841282525749006954422324803062366840741011020877897913151425223890570896286851221628937716412375678349738524763331071]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 43426030529181087765358280440047086810299380483470518012488309666875388258803896239902420730410551444268019772822588360479092263955971504359122318869359762006967284673743178130056762312319059053124803470365109860047369136586377502881984582237855441038744045545804447147606681816267824971505561963241648124241009379214508979640053030680942855088711240230449548210624304753690240248783736233008243167717327843976367199681256890833276011173698936278082664953531231384404477578766722817763870005499082448676444828533815194986475651664946873567253216603467657174042753246978932398453857735465288798046632068735909582403055078223405641906148328034734008128250840497765855054032577913759065282033754152196643456675781082457187927236015561209500345997742475040706716329527188590305526901826249151605220180105265080278434197297825195820269193040688877983919404656327367413789600839497577544478246916388888323250155236832909962421902522611619878129987269850842898432926051086948789204299424439742491872715032045557157148593389770122356846418240269519501171075878396017985288843496960859627497669760589744485971141474213733454424297536116085080746055454642502358301721914564534447216344396357654457855506865330352620423226400460098235998813243783117307678092861477553249697001629234227772699449540474989342477722941208976021815359475098972401308969480183182245993090569691281210855521667927655212129236655887677716088513623040127422762525779803712351031374998039037566540294668549305280003341523932628522130092693577529996306104640847310125867738501305070428863912121369989426046122362462953383954773636058069934642217320320480164053663508560610769385053758692274086621121031807252614912500634294300539387136216485585949815182124467335138319382239258094527264185779039061264875392622121524751588908987276154228005668086429640622665818523779553382883505029934944203162422540208763635395129017127365808591974492794316081913164953482348610422773377368598813326862816604267196218191481379760877592745519424622772158251656017251453599935124322055924896315927586827027693669520287581268967290673670176896993546296955253862968902353881924301640457633011543630155140480063609271137586374639364181268248733281949626989005278539931081386099704102565403455451670144565428885239149181247801680879594870191912271365965139091405474005634446142635042342048422426061836354148489779063814761230876794237944459067030156882608631127928423353981074290298803269767045740738783282807901595733858583371179264275844459712443396941480614191813232376467757793616802871908089125470484781215798773116207370603733810343671651413637589475266498645739335514994301986888911341059480556113245643212627019310584687132731673243514862183985526012441262445693612961356963911772574453338376017743940226813772788811179328990996483432056124488901560520906138227922370370834795639122048431788106637630039256116570515357332675548)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1484759985806724294032754399987240278561178367466674738,30506001937267399659799839384509005,180786690857339584946068480707029899873,5486522377953713192277177360387315661870832226,46825518616197769787405677231235006635960620501555098592421988085984074575,8478225339785099284374141140134929057563367891319972343552098356759750622326065012540005308013469,27748455844689161159221699807058849,2700651024622568861949056900735418999675810,12163153803728328555771884576670774241985103502910233516963,5003631253858670246906098067210683084745932504722510518282454329526243910250895162131315130948565459053225635836488588198,26936258217225494326579274665302952,2971917980834009760903361637249760490939435358554295535264603549058538961466989482,1486422505706690100470352123051400514083757,2971917980834009760903361637249760491251667572728277188770054943110009306417109935,90988825629423440748023746096770632027795907943347,271180036964461582246708094695778294708,895967350459652997957271244291624176793399014009363503146011826084364844020378987267438914304544627760056,85178064450114499509827381686190224109552315240145301561154489,3268310416200443119517873314747,2177973983284185192088931761632634967268284,2177973983284185192088931905767614252424125,43242859934308968200162970861476799,135891429498400879806765327738807767241731078990291406216798461988381891208548932871617687825153268672,999835197529377226767916344217205277752262917137767362,26936109645076196025629157068282820,401546504414265233750728806486720291108759901489477426010223287242,3248500954916242623680628399052,40891873363220765341770686139243470,204715715884220399208252957143729347535,30506011840787566422932642013617105,93547390294867470473851696932787633774436465384402,312791155594304672813306247226280609548454541204332190889419718547678344930331964301243832616630393785101506670861270,271180036964453118732646767208907840472,84329412656446673457810335538000220353195650345114201541011908301806555502650686342742825296492497370964990368732,3288098111949878052395382512607,4277164151737183473802399301421270060223959303263129925645214784271722769268336474079118383155548512878122197036263807971,153389435296661492785401079928677840495056628696046633185722534702773423989983490398254526037802621924,1484751216484646309053753141372181425455228160123083751,8141604117560938647612656664960098464539896412902682369001,265859879706664532434231938141869579243,281815159470440343177881939794753493996,10397712948859085519284512883167426612877940753313593302000,329669071219445976476398262669708631025,2562385146628543879685236877793295411856315154171580821592995821218881360168628266513752020147904674740988333299454811126,10740107763941370598727218389393203460364695084460294260505619794591856648188535290933503811513267907839526079759711403194856937114685402096159431679]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 29074313157669402611401155079371842900913973780491080377535545500075712719032545297557987401524583857595183174682427192781092397493096632779965947627999937352241585152844306646063544210194515461978847509167170949168936384671706008330936004248198666751347149576209912016180839041584438126949216645511622156121278986689544263055494852445695380740429112692687233708177257450845122942229506321709505666786404743674812088368567106957967644971894771216867795672756661918763624137295355939956875018309099262237328411316945368985983294640702584981465164701823840295082741836759000593205492043609447421840627392902295155662708895933659194552189778390997931928391898686952733945847189705358840099916116601944452877845247076166272182958117220770346283807145611807604663571084317908899249189136673952171334562179603837406655629926009605007034345914637861497948183898256139627974857714041168094647645094412868088802146505395706250633694962616397571378052232084815955760624394917541513164494129332261501566927653903120657154242077436562989654301838050822731702050031405173072977721113373779487984128952577379611029554187305285773607140685107915304242112939724310317215079110714607876152347374388818789515822163368295895396353890563986486726697689890075311533623475107316355536815257955957204516038343776577808245694516579487661440294198396898901413373529147488784473478492473785326032930717197788917264871127711296180968060361757617782885544294378958452640004482603777831553330164993586922180083730881572407833539251532822318934948901290447903641021048432187441166990738327497104327481295967112745876122389985942892411078137777499773709105515850422264061399498640492962492912542729885603311101630245583241763114861131620386067159227385880329378591870702262708243581695827492732308517815467109130789320243878917545796830602810845892441876852275888935207349391570504263478011351945669705115210540934466256275440785535251970001443060836510174393460584346530837148803061586544615459435123488866684182399451511602872506560321121743352870931263969642458358859445051457649210544713921632416714897477326049893701779845600520197126157926326943319115661172122492777602712263599047151188744279392668250188969079639423011219841365189952357123619868164482471295967927301106942171264666795668855885461094287404247296323436029376621441471395781375697033861253394673326108556866439314696157941345542899044393173804996492409309680467208183431000963675933222786204463382306752550957592322314888770012474221399855150369993393561930030951645600666176243455540147826783305966998517473909730833670299026712235336112811601998652506919322966597674806636138982770627023358613963280198421096857542967406423193297550523312109975086454840556013895709146835933862635778445900393163204518582564678711230837476092594320769783699462923421730318254201770898625869377204418618188836393841670033622709934640702485072328691403764131183092455551606099548465145413747896123133600)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [69453588510943375320240903202505352586860185356663830508863040341337554089637448274181509112968354859,536890516939954055188328665727260804186389629256197730888697654908541008061598594185841227996041471793587193844440108,69453588567986350900782776674586156084784945762082618314001417202258144427179972832081718046149942317,194748527886597060954438363504550474099199276326016,38944762031595994302880543442181249,189070379496864854987964624077240303554317684999312791309343388320523592004891743705355888773354350396524128921475439750657918810459538365587,610769278558242982471015792687428743032560723571519625473531337780956094235711571714734502096721572449550774992739601,61873882743110768079272929775055310440910392639517419519941906,618778016708024957089659297463383563821025063693919236672551722267,335788009321350976820431059985248549092418940245626232168099896110226654441320071067093857366774434500500921777635517779909287265,38944732330706458010653372845956485,8478221253777267206093353429178288102173041760657167934037520973821384342464839735335241413401992,1400961865891750084465633453931906459156453945992715659,11330123517623202208156931598945993977303735692,38944762046103104120243892710251917,26612591361477507165199202326420878,1604408734238964923575778960157139717014373053010910612,28234342320872701009443107065666965,591068576128544780360652832894323704997129731209319350277740049311599206849892845450184524498091648442616356651769238,1383005125801671045934714585829428514612259402977549719,9247955383469784257010539412779978507558688725901644601683565987150677688472967276192653336035174278624288152,76360477402573207208440233448078914108178658221943413016189484176297246974841695166645567244361698103787872427417,625545030881872990389560292127590518700376228666888038667909655035804658040813195722278148039362769747160874579238299,181446518226377461109133404569010806174,506643178420609789378596670627011254870746479997748722627869940781504414621087,568963797815975158644947618602205246526588218967298111786022056947168623848213268252323741901871204375968,72151889094241677377785172369373940594375877710022597862330004506961988132342058439791805809726415180487008034209,2052652364263131703673407469817862817947043,26611551472500956390102677898501541,1034939117771175215155699198748458941724125364452271923930751941406448942097129968199351573926,362782956644776582141523637359589903657350892000167300296385010425156496432551,362782956644776582141523637359589903717243911648241932155621200850798402510249,60127351070435823495403791928075851378499648167047947722889978654442366091026678142439045469654773185131663433130,7339764534965310485278783194345196701477007832889787253105434380729676490618715461143176136689420280059239852,4991221952191477257376371647003923842541326965194161987686503799561098269394813222597107046152172312549498285,4991221952191477257376371647003923842541326965194161987686503799561098269394813222597107046242264098990562734,40242806535669791468534312994348463,4991221952191477257376371647003923842541326965194161987686503799561098269394813222597107046152187708396641712,3763492480380742175149576854961,74375002863876182695871169075428304710109933692129880006410238138912223357121246229334798653896891826,5278669425574825219746456313267,334955235183432349224363921672242332615463325686747750425623258123222158804705572701766127989574696547418375251402164,492563259969010266074347863476289587102210772677240930037944174574922848823098889360279896002557867275303524046577077,492563259969010266074347863476289587102206249327750934570093071616538090775854948554363403014248733049581369922002358,492563259969010266074347863476289587102210772677240933329756758239464428270808235521151487269290700039354647161445815,492563259969010266073480094297022788757863104994977152869842087461541042920098519430329720704116486423462853923151288,4991221952191477257376371647003923842541326965194161987686503799471873505210916583163504273626868317480394169,7339764534965310485278783194345196701477007832891193323894160997220775707449513978420383064308980223790128570,60127351070435823495403791928197297835180784428111027778475358002861212943835253138568932838140902742963813195195,60127351070435823495399717856244628863008247536734209223020510598447665514079242400315549390816750292400550813116,40888090232352581692427236532256144118098550498870575003127839126004517022882310000645139337423309194722585714109,40888090232352581692427236532256144118098550498870575003127839126004517022882309919515500922078595593202863021502,40888090232352581692427236532256144118098550498870575003127839126369892432215035649066422130257666348116577721791,334955235183432349224363921672242332615463325686747750425623258120229003451451883525284981452171748923163025403387328,492563259969041623048118507342189741717120179728719042022693705671780840811802754038947481928877100932038387480763841,40888090232352581692427236532256144118098550498870575003127839126004517022882309919515500922816627498933043699138,492563259969010266073480090222950957572403796248383687360191657500421260341190065664699680020631824251234081474452931,60127351070435823495297863073367039638770486568958412317372660898392475439601373578785802502244604719329051778500,40888090232352581692427236532256144118098550498870575003127839125273587754687828649275427009551305269995882257861,4753995645838190659735422770630,60127351070435823495403804361703166900021216546930863741114005275093009373570844670442189131758713368686840880583,30830500683885788242436133569863112,895967350459632627597507714153466394155864397437489492394094811109570198020763460464302629425053155040713,4991221952191477257376371647003923842541326965194161987686503799471873505210916583163504273626868317211958730,4991221952191477257376371647003923842541326965194161987686503799471873505210916583163503535594966986419969483,329669314529125802308349581039601458636,5659071313056726954894351014887298145907504599323307020531067139798219528330670840927744939801751999419200562913762975181,80118145535006691931093120421025229823381951795835150123422427517767272096097827270348093831760202530924330589646,200727545178449032575217684648743706063,8478221261237662483628245656983056444003869046838061872688004428323729730462614605489458338242000,993848158881901505218739533760214541955515054213406162,33103031852387927499872723498966483,394060950054177144704482828237968394194915491255153337254486061881583587607404321151008782491968519134930411188231637,69453588502791748512921123805496406009527234985494376325810003917974958341966372416927475744204299734,14274121330313343125339654678985121838117854679,5659071313056726954894351014887298145907504599323307020531067541532730593078239726418268025092402629969949008611971800536,4035078225666223844109835560475036096578664068748859376667227321078288258144254985650749602209119486935613687777535827417,1484759985806680731905747628984504252986890013358955994,291109219538546921698078647983943482368622865270279543829324716526884011361497183442581115204979453624432458195938781383488544219,41657524977319447509379147341180510025884494831068,1676260544721728074391595157166590254883226663133912541,11419359161535729169855591981099876800440966623,11539956793566767907522352779190488504581059394578235599136612443198135275863735779401740374136157576395600885768093858671506501977349601,7602010046388251346548968652300633465540619957452421668322,610794830793294707874279549220054087493399963955384584750673463404980189115407748596989187039235671231458508260253156,12357666999155939568526131598242592529977259321423588458279430480428739750959928579374087063749000899172164948565017867170577634696469990,460482531938762122030161655960670325908547441561801526204677346931833199566312,5308433183386240469683058154985,2313979915028008040275751801677381080554986,669741501215052879916647627000404743658987,7339764534965310485265852365239722073850566941724608029318872756339486468760509494867000191908206456818736620,60127351070435823495297862576043803233507193903571631820787523650320587443449200512169488602943959206100696407533,181244044937473800445988390233830422494896011615726,204632709733331668595484455248590324832108215868911,153389435296661493210359900103718642407980814937285130576215392978013339061102650426143488057677716976,13732513044828362192295763604326799542092346161877555256817,546330414350060317990332125799216692402529003939438540164006256114,19262901070472419506052727257298001258030674167316263275115388155767411358623116140734028386846530160578152511853425186129218953485065715,492563259969010266074347863476289587102210772677240930037743307319390475038656144098737250677242591901080674942164469,40888090232352581692427236532256188584071063049342857207511993460285035593707251908524796194244000149455256002038,25962752094399687247799226938990073,2308641084900911383697794528023898035068410,568963797815975158644947848334614919059086472108879017343211612114921872234292639442728675976582231334395,26043505326505768456881824881745405,81961393128635881996087342879671699260567886218752391474060798,48253450042457821311018877688391222930506287132609508742449175476135097884026381869454682335278381471413741657599]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 459585567084628336413346561081557610285596960772952264895065384314257985436272539016144692133522400998809919338510661367867190328043403231324417945507581112754180836362317659670903492937649657268559150508193425109472267076957543406123891839525484138602824536412239778172316356011253682348874106655347441790669056157063614446377150043749424704816377363743352989439707360356004749379624642031241170578278492667836941247521547336491864771446964069172448493056801584113664435568117940078197075539803186384512056368250820644229952654890098729526126574605360232705509827578381058706262443400614417223479514382637045978542143435846977085175747329919960200515689553604346868028450183249578975863445094197846698307839894139385006374120561003587871645425812510299148837881421493112073982204550896191633821291490400007270401686257552011584883210572199549726729696851113055420657823250793600986650991633749433090524882044737933612137768241692629634956372360038046291194478529861399438390582486979204747524839090788005938580067686075377707124524406464736860172656493857425097671482614245783424161407575088984379342324952761856181286198268758801689494960016801025321159661550992198323972084816861793967009772997000652531161725145512986510799670220881954446869207063365406458384398638608682057701581661225645576913259543538829109819343214987122920790767791360354407687123995578958559538192637647233481502100772462504811939652516140191640264338548517700226404483472423272732247070785113376223534549057591618466888515077874222689164254288993603545394550966656508878260648646702366742409674996737040800772083134285197675043611838476138369519011130302811167596820992946475995622991537064731564678648727253880482841892490301361903522930439792556948060535709044437139111055030451444127836710799174524479197706962194373926031334066328911635039875889517550130405308287055205857796559656141532545911210687337187957237414751060422650408062527321267682445443109218992626155616585969915055957699366520910939231156954010203022737250962999351028447315800269590245498719918981863398975887916751550889971921500410982385621498781597187181913149813325556766990767432208174620446443093136146447509569406942762167482410066346887743736275683864228285213797699183946574816986433127705055182716284104568298189963927799694233611903775237524501847364533623699142343477076242780397306739002602652141344314286545280246620076712967054121144219215637390196792856178301639679800666972254661497013112468202500152733645280581500285868562115413555001356384474039035300902268349998470110280441671927342548755936483809218669147473293018698367339332048587099894633344200269703805465995953045656764933064244524655218284703041634238624084034910928027351144409106057563514747928959292200157635143388910824744697225317120909767212242758378683787702113871952064132466223525228506336435879162716249250781124877012943224969907519851468971152379456107736201841139362115725011685643252629168734195617396550833486568862577288179277466240425371562300761544204850449154637013616019465611569202373148757268845047009667765516282494969526858147627706694253701295691574063704257364124512447168665036260945163917054870124523741814037486559964792275027482898081940777276851475572375054015585801378654326004124960)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [40888090232352581692427236532256144118098550498870575003127839126004517022882310000645139336685277280195506707970,239227898507727101862814604655781795711739308517119557355198828817394878804801394264415749,30830530399283614961624373072928262,1666421763983134422037521062209214015279156966684348604653214488986957187673390813234607857161,3149774629902527491377424965244315394358397948363295994481310404923895492759690762,72151889094243864628509955381298313096602995331387951031760897719398413902948468392791005185649638693664031088139,10293790752360455773378928189012810278890084815933649224707274339253021600186757054970642382167699190679346700,24989711411647998040291584386440718,4852118226154568020626876273636356935179471539064174672771486492613778211197976853096503852192359557646229267370488208927,44707944967666227636222953763814261347355184023525069257295039691112274971280098972122278573612877203765274176221568091397679,43384541905146686984024288078896938497927843195094980853126563895613400965879206408301929600171836517839055866769920646815288,3723878398533854619153827798585,38182514079275920859862223002201929172376903611741159085737649137219872736284053567313192130187426015626473348681,11285489353472046237727025467569829245357661770,30506011840787566422932644429537128,33103002145452433817878504135171945,26936109630568790988305232090537834,43893263878561597967836410917658503,70273907754914997984717938148335276091727906804831828143681586850829814311424583404071102071051493257,10714344916158707364825774562563932565050718394035302411223096564658390827926819980343758469308309,1256584572275301336740377829735716220275715086841538154044577813425048323070714757253927042642578567864219,21905774932366479032794878293680028,1559551234007481323756235237268949200290469786037624733,9101171472046152681887956761720338328186959551204453108951444557962611321249656261677340644669661074725904286,186099059659946522308851758686101839775,42269215117471162128214846781693856,204715715527669489230079178401102569377,1131158866713344300948978921954950078209831324142781367602985920176084634462028134268779554380765890453419,5659434593892025078705513553039248320969543148775769139320498489301126129751802653957847947593521353345964061045496586167,610769278558242982470815523531455715851806759399229655408574082042681155298938588318595082474487646977692478445035448,10714344916159071630103354208024780756417002891266689895021396044912397366519650433772763870240699,689609666462924368436621497509103896442095417084798951732168189672715351780664842433805450711587473075690570111885252,46359112196560707214494523513956746411274277677656531112190516820174199147357107954045455231025997176430536802086130871803845,87771913553172130732652745216523735572898096456350806179518083103173185477217423759078816863163097031,82524282461751063880414719057420986236746911721324614669139677805404854320555230701268124285388756022496201908179,10073764948944221665089687384939092471425372318610917372311705464612086610176967992147641313881216345119498207,5890273409659585289928808630840442874929682881887692017375016416257033926552241845899026563350755010966298623]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 43802809607256286271506486319746947167104770475869080316530947189576884275350081849157778550078547097550889540488118085374022160963400622432939274032227143411327120894501570266190535264712433875111213252109348467399120929349862863413397231276531749738522603789665066037058599980256120309364888601788115541867344589458862603519880957037271019580136989530344270994111123371013651957475217898883721624967774122770991901433959078675383832457639732143082935331818235517061461015645818076483920451357852159514067564751482544333510242709854276862121111058888570728908461277179992895053845063623404964243625653622685174538439368423992519436315404112049354871627470855523531115572075964101017104126160204723617609184090880485723450381118304127285710917767298607912320092093190853930567713871225896571228776660656456379760079656557167133112641644008924209143406607545032051403505504666645156032777721408895780039314799500931688949691507522265637476299436565314494044322005849613299957412377790080014316086798684030958837675330223320812597212094630114701063038388983814315136720790254677327740823819490921163863291223916068510522292089906491071562280241149873120664861730958695138895204855100331593640118888364970806195755669519249602387340031891473149399951702479018575536494222329612026148625800357578806452779574528500658677036689311173366601318360415301761925659808605248833392360497401381670961899934835580071762687975229612180523526926097449278691249825899337719495294989316645480991030162603277955960771925019311708538293860537267840065843708659210331914078494579329525989731640361909294712107437536402947326249753952566497524498497929253191398069492558385611420851227094019717579098362364786349170951666707075271190139976094048505807041992338251802512418174646794426212303066329239813574981988546380722476244051792812813936087810993150959289668076480606761480407311717588175234020801805888948638099316127321587790798154867915434040212927566595921129161351395462607685554538711864409065013370588762220478484753523630282609376008476963939324638796215505935013491219942150330165855171204535803751125756355251184331712057299231720397100609076264523582738138698114287850868641947678468610685770342129675120041944111711769762387922810192133054031840507213054419482558078346009512034869441139058610558570384533676007292158210641890067259000052987614802053562640805174671586157879468027681876419379372441046989819569821048676358074618775654325008642760294264062251896183238986978259157307836333828363242686090740570015143201055189616148756784798145604354470820793140921454709398148959145847066817001216894810973955060759482158938389888169189526669164607667636256674272452356039830615650711717768315454704184521911235939574859363137598249285657245213441523749845128197644588828424655234479761947318581718543919668897371827719251314567435868726945641569713540864001004461438909723958842408785330901738793015476996838020598520027686761424966299178878)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1307903432148279707620333808906730049444667772709387452360704301386116655250086880501284577657,281815159004974888111431009471082799483,1419778842146177923113888111457722669289358371941215608805399743338635204157644786167257290893329194970111570810071135452546583339395,736946020677911906374328572157560949718421412793393472580284833455951036512182896441899569842143448277381,397747367876048603838521739,26692542433822621910448136922898836,84332220559478165334628575990870810644554076149381457779275735841517710988797254466249467984645864061037410001302,27098388730156734698179630943642008,2700651025271695108202441393321888502423962,24978190467495476760430668757238696766329659803,1034939616672985752487077775895377082222090807045850400080026600244675774762805736805958263196,6037057321082949866670905975261675487544560600254898180110844310366147482983070218331452027349155969729929631,1666421763983253008515536925824384956660827309568353114879931943329921003729875292330321682848,84328109949232791164010595184050185067222529878939603701043815070457797483469201430705598289663187118632606998948,289791906777763158809924283651164086693,43567457720965612307584063237169575,5538120698924786477782841286225778126550936486504569291072441422996423801377133620564677728204646044559332051062089687499,736945473765008528646350827058309996038132977785490690049693732965137343969251749371530675229006929961457,568963797081648111225378826582659367826302527823815209757235184024116584408806530983114428906390557925875,48555884101302960529916,72153265200133239710631514839343695160991861926122400377630039738031197311728938077503403192820475311505730019837,41945280950100164644334571042841087]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4039585260217563176702227465637128786315154000811693510323659458354689343420948043614118336488828065560008118717794437717047980326178770435783674348752322063812255105906517820808806334958896261455513788350845859152401800364017081365499861341865052147554698658775927458934971666035521163795639972771686695600392494186372779250299617669963967212185318884017367092957175286327919485941349140536409357762445301213439897548314165043452043283761815161730619146712511785008926851666879437137983305409322065297429926884322086859689878377750504911471771279725591098683087426961293585408893073063424818770298116376752385670682452164196524233739780644626254314583479373970205232201394954250981339542810514770529574565904244964701267909446148214821265210282723338055356839402572105100761247804157237262051668360979307732299376809349194661863756693661646002397726699484206783342665247860142680646431357038981746323716554737000041077868826534715079868731825851223023073032326598464115841128149190656949364312191191659502861281157911152057891504318017138721526677990219079669802840312997604191883420412300829948119188875461066271292233133218073580918296374192392182180794231269296625616976427491501291201826254615880515353047392855596549982551566772811866551143183744560640366211408082660840412565682249997574444831622725522696544469747350377544078938425821162794673258183858630909846105664488001077855493425145378020777145897486766138514346181862542315539740537497074582234417811468893938751106589799530898126477715557142046841150416692791482448585409628185035054991305950880812680650493240456942774734924372891107494791502097329494381453104138524625787847879748355518023959960441563949421680282254508379332368187931946991991553135526435454712940973020238359439682155321322146663876151325370873585457958474013311159188609814035294245016862325947119111656424873039116730735864341342114109961568453043059757577563867514944620984755031049869419968155171209193669994529478287000383052099073314949224094569846282281331914329340538048378410188818919427750625811529805730293110510217629123316102526037560343674640014012307301863855027857789648657607791066945097158614662164507844849665176255703604032806081221177700177847799312247034566377438114966444023012070112831311607677803585814768777199626709199761700779451271071248047064447455362318869348580445955096914092676466499300361650816936002717142896772787391256377038312290585725177649571774564617547667367610572159747999177361935462139602603768487165771200373720971525294359975123667615069592894543564772150021379903676272022243159124053290183767101734288375751703876242561494907692256207340786939079130255799002658871424097740743257629230308237171257896748819589317560292104206899339501612580585728901999046150975402971683489740999824606527715989992161924197684900946500197109466962351237909990)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [206045106109543777319895989802288390938,10981343295648821125125152275835126579376056459329883605982269837932845115203436454706351089754908,367550364733101961323340660517142537116,689600648206190428340691351823630655000357602390863492519372040683200187708102276032459861566555954541529056134931371,10981343295648821125125152275835126579376056459329883605982269837932845105531291793819397209039836,1238668801588603683580922799089782136527095239327600567937649497608088410126948778248138033333839511790573,10981343295648821125125152275835126579376056459329883605982269837932845105531291883911181234185212,13786422129868417638405331444699535226424017750956311589409272032658335795785467957525886462845378936907835905610552231157551365487398574895248450559]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 9315707245457329745998540707402496131277209289858334524342340561051589757508908437729117176659588816620538421307336535906228005256853932402363435601602925464623062410063383751444467524810074975802221107069959912939903438256837028628512689733611234393203500179531178875066020670385479844768782650673188027221955473978856644412707241498145079060417376898560831485272891328313192726664060672671193378919927984780985093314233933371991967631707516681431191203208737329668004350504904931408251215382870171006863795005613321092047125233449664780269829807032626021928042361729519825704896869729513521554105077613938847681979256887864579387862348351817776466445156095377122767381402992057208826375273536798529207761370224373844123361812135919699614331549296473352410495396204067759086821458040285225181956669785787851993299016230020949582483884125915023350004277970388573547025627874874302106144886589180848754022199880705264619429017279331946925432004385725100769867464752505000931975864375820688766249917064185944307529948863691103642383257995842720760841404298402080398639938463814620008140134356263219514842595159316359602429951821065136536134019522679552867768818300400926559318223899412202382893272634974208751162398468381853454491684045211729478292152629635045855523348216604195368745342368320847741018555457804377062105664789135450496536431225309490684982420437950228759098483587792710083234648813539727944468789607213242271825044577395742173216327680220771491986619004580571544784512295293338823402609759180733571581154589821081992092215452728679946561951335001752936005742140044458649801544175436840123408613148212194122644717129745838819457019824693118301045896803880726273338563424674783037931121050251615529322375007156047354899768799571004943936629650805105703501436654472769205625438557770020481489787298760721849513497430597277275650816324195514040118622134750807263452149717838401356271394345163452303056780047939297695188865494295360793451181975198234615669408040915805279876776741596225446141649038955519041346431558490055576601432294671373426260948609322844787157240532420480785439282194317279160791583578429803203578315672434139382097353613532552756864637120671074852058968659129001395839997835922984830201243636945814510358117041948006790750516686431055902070349833189021440930659413712082457795073190155804696419044565070584867655936872494847573966073613178828946626925090250619345820884165100139070038623017921767494156627618934018442997937866345140313203091361728500474814326270634980556522459749335502581167181154529940612817907738904298899160174666600940418591770538323726654608047562806975262553908516915968892113879336416678837189206718549419519537576460410395071827080699251289517658564288685078871183942796987905695032618305472511534107221857141505268360)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1340496007769631485000628939921280100021491267008042432370882548575786756046300267800218936435,4660951425692861327158303347365145541233070307934502322470959186881061276258529858215284253024636048402130038,402582038136814802204468347,4660951425692861327158303347365145541233070307932694320996768795868507804972772119012361706333291598288364670,60127351070435823495399717856244628863007695370053355274308306374974428511562956833920769450426696170452247749759,1069676919372557115727129191552,59181208705353994871937,24130642357928786941123494534480147518530692231,251835719138435760653904160820582820023403822498477087054223623116780027399842625203726859993097320205932999185437329613834527881,69453588510943373377342278567103749169145136952239366676901033535949646758453848130343149196732900490,72151889094237849622254986502089550953476309346851014405987636552559300747475126256294644862895667861572678689931,4660951425692861433088650268823482205855567513412977166228161971819473184495298389013161232212678663374742669,5120268714971372010766963156110,7358112523893397939515451547206047355651845243914908654118960736011659537629152769770085746578311636809688208,4287430837427688348562033910807993319072670424870970651570755878689846449943324148829871747341492385364934877121693721746,60127351070435823495403791928258006238062838461577261163930848501067572600300894041253377291220617724724775068854,1034939117892732813243817557272740246528524090215460473259072721766658910069528704510094058873,1959754944575300418462938020763658014799141773732364118150188397068257832694767607747791299967,60127351070435823495297863073367039643293836058952234663918298077108367714359622144773808075513196861619827746209,10055266896297555155013064608819407422355191509317907579173240747406106660177764580203579706081894210253989284,8018640125298371652715586179354614435952791069683799332987293050972648407202449609657216903784240332383823271,69453588510943372952316751291828536134647062660624729046748964151847754595532753652670305816388150699,2562385144975188253885523998611204152321994775049029295582543570817189098818986534224404179381968539038577990146071831980,20991059103942352348966362275413363649283365521315144901953897732430669743317160946336301316516781546952935212024401326351790,69453588510943372952316751291828536134647062660624729046748964151847754595532753652670305816388150706,38944762041267400769707977877267891,329669314529125802308349574435015501236,38944762046106646003205631482799541,80118145535006691931093120421025229823380516178668540123765440891534239789650063668267527203724502342098105771446,30506001942105612253898731960378808,568963797081648111225378826582659367826302527823815224731050744581110052760544697497142050282825645663673,568963797014870013267477034872736415883151447540629509945765449884138200871768798745746481011897866298810,70273907754913008691772299001766654562735319521471426319078397459960052455517010766083051937549362619,70273907754918976570609216441472519149713081371552631792887965632569338023239728680047202338055759292,568963797815975166602241136625289835870972994129705415554488406611274333213747690312313827772225128867261,568963797682410783748648034897755799628962111703475432150133948865458166864945195189441280750838205228478,568963797682467820755985400508171316108237574291984873265156595080475978797527117865834654178611340355007,4660951425692861327158303347365145541233070307932694320996768795868507804973177965280887572998100136665130432,4660951425692861327158303347365145541233070307932694320996768795868507804973015706004058359634708558654842305,69453588510943375320285367364772482005902836614907166665478696015449160066228599986440547754750092738,69453588510943375320011163555385369230470230816337117899037380011974213610645565420183145735386146243,568963797081648130623413479034923848418521880537233092142027951986540653623698150558179883892411889460676,625545331550389954319671926292982033500804587876151883257159361441739973431179941776301102743984465788608352897574341,69453588510943373377342271329656298311008323992818211256630540959834692358833155681278860530177648070,70273907754908035337724610397634257293531574587140473152726062497357291877962893288877176927778088391,4660951425692861327158303347365145541233083794490255861571771621016793678474837410973072163841248403212314056,8478221253777267480297162816318026774262910912704415626460136995581661638700316617009324821161417,568963797815975159639715826888276845695621520074213654148102295448406289047252013808080869596757871404490,69453588576129521452295353226863188664431969763174219505391105612757975529999139115224383070020937163,69453588576129521452058211028105165096204496385876426670107608684162743654846329983176176980518348236,69453588543536945830706433647810034081654445809052932371452628673984496465176229186962789681583990221,8478221261734560724123675466000494253632479067579535805300815344955140098418189509766325936956878,69453588551689068443634068411154279813013626831990670252372332501734139904391136114980999329931699663,4660951425692861327158303347365145541233070307932694320996768795868507804973177995015627770343489240637220304,4660951425692861327158303347365145541233070307932694198364197894574507642301615842109976038736254231151486417,4660951425692861327158303347365145541233070307932694320996765872731406891910670626046143152102192854167823826,4660951425692861327158303347365145541233070307932694320996768795734681553716507033415808584668232166032909779,620619780107341599813061336035800611816527506617228933990911793183713721310518943387249503538496202325673047465502164,4660951425692861327158303347365145541233083794490255861571771621016793677145284787686100343938894579095414229,568963797081648111225378826582659367826302527823815209757235184024113261095418249929297841259173648639446,9101171472046419716939565126837368647558298431498109811794057573012444502975995551392629736976994633032771031,4660951425692861327158303347365145541233083794490256082290048563734542081061599218102703454589328261541635544,4660951425692861327158303347365145541233083794490256082290048563734542081062167194898666490995601573735933401,312791155337428336575126085809072310466816507818497480309951225910425564898262305684135929711445463521037468204901850,9321347339181199526631240429350830891333738368152413948563399408551293993958215121657918380949446349794944475,4660951425692861327158303347365145541233070307932694320996768796091515256958078350427718888933672225563846108,536890516939989891651416689359617874996453347713959809576433774122344389388021736759735026569595416742487139205359069,79967838809709166604508193662830712253628472495538409460335977406293636521158869098639360055071603776447397864926,20991059103942352348966362275413363649283365528735790931576445329856860932116191626257249893051115887938137165970769216382431,77713237930246286705734292289912948707347817248586420978214531886035624046229917522273187930727278928153425323488,80569065710899267910847900695608782532636647228058937940994597707418790220769281389525045912763157671040258254305,79967838809709166604508193662830712253628472495538408054093531218706544710339941627998338969176656883064082900450,4660951425692861327158303347365145541233083794490657865840970619011871039052519623537121855446933780190832099,79516918633816590624753413388247159544372341446148010638917731352172360577517936806853308761486781292081951385060,9853439018090428861991311945044348157029869495994759522786438889190244782290031360727231753165346726628926949,9706655106667064285248219407745014592818889336687989530867233203469481718220368333010750565766298682689431014,9780047062378746573619765676394681374924379416341374526826836046329863250255199846868991159465822704659178983,9486479239532017420133580601796014246502419097727834542988424674888337122115873791436028784667726616780187112,9559871195243699708505126870445681028607909177381219538948027517748718654150705305294269378367250638749935081,554533307496420537271335299103317492842281414272568198775601396432879935305046172463705943616964896234,4660951425692861327158303347365145541233070307934502322470959186881044940045812426415436578399866310059206123,568963797081648111225378826582659367826302528225819478956233179101478491156745703226666764687074595546604,568963797081648111225378826582659367826302527823815224731050833827650978506737731480827999327876970292717,4660951425692861327158303347365145541233070307932694320996768430716122260445066280848139210399160552550147566,689573290951016261588486247115889700822033237767719063174978391471909928391913520752569557048488638396072651397375471,38182514079275919992080821021615272273781311962584631475895571763273682387631899873521454887070197816472268547568,75759250501384472633430338871375566663487659819736934310005240264849061360122561121759316871683128638807105185265,1191613656427102783389511610013704184496827013724124545635488672664629845046017650592394962475228638324210,312791155337428336575126085809072310466816507818497480309951225910425564898262305684135929715072093243796980444014067,38182514079275919992080821021615272273781311962584631475895571763273682387631899873521454887070197816472268547572,5406898473399802287928655892467115184188288320243784250266646884016387453004812671383817968099103999019853677587073181173,5084117238639342405827668242894783325798715340352977533274179435280930544287360364166953056802415625859468338331299980790,620619780107341603640916986545874557717940457774186572497646321552761353560528463080282780589411182955924423906010615,8478221253777267243154964058294458546789533614911580342963208400349786485891184568803235318572536,69453588510943372952316751291828536111609195291020010746359607149965881455741795800927158095143085561,4660951425692861327158303347365145541233070307932694320996767699742279806795989312517263035785835394715723258,38182514079275919992080821021615272273781311962584631877605529977581826811255159048008225288670756590314953221627,568963797081648111225378826582659367826304174132111311227022902956151571917059890251509963587576198702588,568963797081648111225378826582659367826302528225819505899382219960578638443813920768839032229758981219837,568963797081648111225378826582659367826304174132111311227022902956151571917149024352928164074763742979582,69453588510943372952316751291828536111609195291020010746359607149965881435937173762014181091564430847]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 293402042379685056270308234438640642061190031853006929961653670393217306645333279424162204542182994460600063158154984903381066008349462190601718043675821495805964251787295457765415664323666724343654896315413428031917355823421479945441249196867226115147979438399957250605085611293916799692683316328496353007337176187975936649606290963904843288581696148663366586558053626943827526604300909308207801467722666253782914281542802053841703610195624227125139945465465776432470804111730618388997933842724901674942076788872165835908365905361617208575703066724295490999018885365644183567549871683217793770193836705220514409829347298407890102616962011086270135701668828359244974635842784784893692992657563115692154916410920419440306819939540339830639653572778085013189401152145478763281543731836931331531160595110766780654270576534110191473976100329295329519809350801659605745525628475313160997420683073815897714744294818098411291914505274293280469915201309367653889937607363499596767101820349997881305932000635714654848904238215145861581064578679198285859611204953002637155514304996659328385828278359938328297733075206692881504678448568682469397937106888473674658780268121506836013532073685895917226791276834834539242553388097472893428802814406048625688316879952703693828041273443772142426515751900430965317532099309872195338630489790690904688827573380463960391160589688582699350970642303731190685568922799536489345767111331008238589469017340846880408914064298862690951027139299698829985218713846047959789704898132061129738296466916408044710584710996207309770553128454676742981568521575271318267250793804727866688990261409655777534156498858433989785978520445559800873601727008422953341248541232205858488481540118956184962734934318952647060875816300692692094088916870585939989688133157232413133434602614968029448603002103696279406056593036257151366082893444128018157356030921920460422760231839345139638376958712186952600686876281253587317338455603301874154536020904527626489702438648919960047949494413185920764373193581124990010808427706256569915624083398841978104783140033102902226259877296785940888324445558318023987974232899599230271937200321390613938464482894355214186306853141360013810690860048832441167909340912382793021785555873085390030446709654453269144880941875993686829791727171260140117879698837248561436225424038612320496183613903248813526813670456741645210733628819909298377821219517129355289490481298584077783819893808663578113441781768185775028442020468256070463844336827391289549571388159418460681551756122019122583236278723939095725573078962081228020438799889288118324574577305847132788835278418323485686250754535442954473032219750502584740117868352032811596691946495929279766784708206845256466155861933223283381457996299423283605565674591343174573402863864729175197213329127991230264973037346732075914773920499466758551327369189285024458248996748810049581396409896138686677031094941293847960609828019084630781982505262298971123620460308813006390048187542686254642557397461470250357387177201517323037156998280387027323364644600879223916634552323312828692247084209713546892414842006203086021526477595702765667992826858478739944851759856841727844158753293620660932260)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4660951425692861327158303347365145541233070307932694320996768795823906314575954459720986923089411835642881536,8478221261734560724123675466000494253632479067579535805300815344955140098418189509766325936956929,568963797081648111225378826582659367826302527823815209757235184024117913636772599292972663655938356520451,568963797081648111225378826582659367826304174132111311227022902956151571511471122927877726083850312984069,568963797081648111225378826582659367826302527824035928034177901772520501210064293256404371870434271012358,5084119701715686570274836457424559090496409414142233638775104167283467278108092515254473453821925461906585323437937501703,4660951425692861327158303347365145541233083794490657865840970619011871039052032835805532490816916025799452168,4660951425692861327158303347365145541233083794490657865840970619011871039052519623540749371009747588198016521,568963797081648111225378826582659367826304174132111311227022902956151571511471121718951906469221138277898,2562385144524212933223432894947920367344160830238665081749616140019491346233603120015257307069144377534677235263860745739,9780047062378746573619765676394681374924379416341374526826836046329863250255199846868991159591932291660752396,568963797081648111225378826582659367826302528225819478956233179101478491075675489561461344058288755549709,568963797081648111225378826582659367826302527824035928034177901772520500966586242702240306681250536597006,69453588510943372952316751291828536111609195340065854364774557995785948538398333057620906720576513551,69453588510943372952316751291828536111609195291020010746359607149965881356700546700743013259657979408,4660951425692861327158303347365145541233070307934502322455985371320487947907013202587496850535183082277938705,40888090232352581692427236532256144118098550498870575003127839126369892432215036866119943119362726864131285165586,568963797081648111225378826582659367826302527823815209760158454973063627773621415139277666656939885569555,9101171472046419716934094449686662743585134037174171831353012420356279214990612439635074237051223015231170068,25077355767040583932146608134026433484792599893680174401145966465748864416092595114176831323562179500168209109407407698229359559166764565,8478221257755974832845382328757436268457912346775886598922033605431428283272913533666058932692502,4660951425692861327158303347365145541233070307932694198331270627525573947848476251860726079174076930573051415,568963797081648111225378826582659367826302527823815209757235184024111931461754459853953183118516077831704,74556796699002082770026141793591496762018746006527144566265068211490817600875507112317009429644872491862895732249,1110982845708758869814038195178343349965989833131730407647855474471628646701162637067694630583037071566362,4660951425692861327158303347365145541233070307932694320996768795823906314575710872729290269787994875276404251,641552095899126890594910202451484827536228286309228138193406077928261122477826600202605373906199930672472114033960476,4660951425692861327158303347365145541233070307932694320996768430448496981849981321808082090717239964514493981,568963797081648111225378826582659367826304174132111311227022902956151571511391885092038209253978908239390,568963797081648111225378826582659367826302528225819505899382219960578638443813918350249289030580148741663,72151925796941501508868749539086057897256160316134052508320549428628917839257463910338216986069926813784093074976,4660951425692861327158303347365145541233070311225913392327739145917060206131723648841849666399319561049581089,655096535529137492824131122485909194781724446683450650298670592401293453563310189386498555639856097069406164514612770,21156353386433832176714490749204292652429867403964450104825848516706492494476026959764515846043409809675184619780761490400803,568963797081648111225378826582659367826302527824035928034177901772520500885516029037034795960680671454756,76360514105272210953628029806998247070545808098961025842302261677650029429889287932529454519850936535396057720357,2562385144524212933223432894947920367344160830238665081749615738186876619069583606145568897629460866607218381690985621030,568963797081648111225378826582659367826302527824035928034177901772520500885436791200457373323670434457127,1408686130622429187626864146515445964922301074232227123303906938655645725126550904302396673137768563212020751310273376335852854158888,9835091029162508289898425377881931461503496976081413273805526049329029222651808246166470040927097084478334505,2562385144524212933223432894947920367344160830238665122205995203663773746130784450673768517098529263718734435676600772138,72151889094243864628509955381237604693720941297921717847172662753565838689228089032751886047845297934751368324651,1508504272357902779361100048613597720944489663259715387973563291067961395380850653662509037853273811891200284836353807205762267719212,74556833401701907201503267245123640203900377268218293915569029716499593584639379645053957057365368677161228150317,72151925796941501508868749539025349494374106282667819323732314462796342625537084550299097848265586054871430309422,76360477402574574240143222830531646922070606735296758747083792434070013081470701387270066854313712799523511838255,38182514079275919992080821021615272273781311962599443025657577731371925992266015081414751710637762020119079396912,312791155337428336575126085809072310466816507818497480309348060107642979959348431354488977457426198520602076270143025,568963797081648111225378826582659367826302527823815209760889473411563156446897740416515584894947922388530,568963797081648111225378826582659367826302527823815209757235184024113261095398436842859495389127952672307,568963797081648111225378826582659367826304174132111311227022902956151571511471119300362253361826330945076,69453588510943372952316751291828536111609195291020010746805741835988755216636091012543568160409888309,655096535529137492824131122485909194781724446683450650298670592401293453563266630584427527997140414461968075265779254,175401428183083481921464366653289968014589962921527,38182514079275919992080821021615272273781311962584631877605526982599551909411956857860798773391359366661572503096,45397291991281622432986998238623500893394249647013821012076148044541971387874096940990382925785516479115952236089,4660951425692861327158303347365145541233070307932694320996768430493098472247286155082850180563953644671706682,4660951425692861327158303347365145541233083794490256082290048563734542081062086065261460810133520413905495611,9633263150955381996876673139095347810713399257034604534907630360609100186185536819152509972192884247721256508,173312846941665953191645108218302752356662260053596439394677208333411865360429443870415127601165296112091919416528354117247149629,4660951425692861327158303347365145541233070307934502322455986467625165469132973909213556133668806135608616510,4660951425692861327158303347365145541233070307932694320996767699742279806795583466248737169121026857144264256,379113286967701950904647149922719249815792866083529458476657490151938228773183837682595588245323889938716127298402271207731865153,4660951425692861437162722221492445331362168071918088573867957320425172818252350312908178692223076056984299074,2085277791157123853887706084028083634884907426127991445320163212180063474553706351842123863759587452129642016201885651459649596139075,72151889094243864628509958862500259562227436385597454874918543456758894270662111115999724299961777022484997056068,591068576128544780360652820672604866869884074823446768330997518791744590816378213259706143437105318536417169998194245,84326733843337401075617744198728929975665838791886815913888407690723122101047332700343189122856464686614755518022,4660951425692861327158303347365145541233070307932694320996768795868507804973015706004058359634708558386406983,91052789640346648619211498557200167620925239230277012718419639815550843604112030336580234335903393353,591068576128544786375659087868176146316056902880859443630245130138011086261005200791050703409968613640683302441559626,59181641086106890413643,40891873363220322493805533695616588,40290121040363933247053,30587111768641968197348766554433182,312791155337428336575126085809072310570569838498804318688909909563670155585435079722737216882716556469638010306143906,7358117004203735438068789089669671720191309405242245074346654093476991670535511332925432066834496687710512937,60277657795733348821882788339348910616112185622657664257691502585241857393446697299403072508746288771251333867319,898207095201810431806486723137714011187390964110440560225963998730181643851700790750336851146834163378012,38182514079275919992080821021615272285541887804940305624648136930532394565363469056230250270562869420553968658270,38182514079275919992080821021615272285541887791453749670021047337889154785214597942696828137553995386448169248626,7358117004203735438068789089669671720191309405242244731055678856112548128916959224505591071665536610517231542,60277694498437000708659539123467491978407636704262481157864850587349937244227719636842984376031262472864436168676,4045167602329156893125336633343533199552717997606197985345081708321216473343619234305312028631719817523146228555239761918,59181208705353994872831]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 578873332150269368037022598177203456267604594544751783841879980382881829621261639833451161154426387242611985033685582741448053081477231705621101631295012977693183473058028000639461600751024703492681809421339184108808342161473121712682915720252622902087740898027517878656316660961371498016285688987399738229968347674727399910130350029299280963636382469995695039041386949067598758600879328270398322357572108509355053016859544383152990558272373110440526252300513587904037555496906955739058075261949887781697387426277774984790916167426553949598527384899735879850731419779694065122595829828896098589976550539122167531880165392807545299825747384593091040616986807984065764037353670035391439516591046969100117962633378773783697772118790789240805433226041085255076241129580797130528755304569033232639533207753285808027332880711675326188743086385607618084814921521093564255526743144057779538663093010400095312986835545030882406417903013306537119976511787826820585308497457472818825740483866035569210817120757828880340654282812321395292210455864819436286191322988743331582319118836306530013108487731688166951614609720991056502389106282806816606969156756677850430407348612323114104094356192725548688314120198132270183245059619552745841638201510087822872709593675333751168541251778038339102033368057175837926342369042990438239427103954882182314790519812533111872383473760536398038920652372761118288677080534348949253273706582096017021574314969551946369629391468910601572928522604336121934203173015242152983195367091005889769802507636619748487697084353264031677282675297041269616254457366342406100322261747394355905095160948912102992029816213290404633467116685296891664185406996691104630666244871000297742568053307664416972621974353596091911823551659321519729104750741799804547274499242517667832069595453102702991186740018725807187008278536174983914471751216379143850771963668516931640128424171911861481598043383610559906406667699213669503789841805487467673810956024123130213520785015284075445861185564670714070058193578330590138401393897533562979919381804240461659834967410477743695436830635130545893792043662077609878252636477376255787378307734139095197683598567764881260111880173586052610824759006210301999711149828606352725947785255746834942632323906838868885245731801979271736837366140257283844254317359096628198619889452906570169051063964343439135065383605646490829686025237409533074225028827709542214117297925633024650091076148093655079516535570879140582662869371697466135767293421904634860842091644654138350643009593714826171945509282692111685971423243035820820023913449258317812034155441038557049040241114708035542738040709465515932441155791192803035449960366675878689768325318168289005435943455603816796679385183753407384479560654712469224310459430396388092331516148809183850593917777095787034225981728196045509345978955389579854664461408637445085783560211298616583024627650889959448683870612781457590985278304043689643363826490525219344611973133401872116120345055550851389742518608471227656950831066586297057259263235436367150673566518581057185499463536065990057435545035740564495191415138076227138956529192292498)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [898207642114713798592381480672567348656165698882109952521445172865301284537977129598079766615114939213835,74556833401701907201482895889620885997912276312099099366926053303349093587769587567623633499528358338164540156032,898207642114713798592381769697764158104979162217940607608389761676881022727484141257002819047949527525695,4660951425692861327158303347365145542779115416091744880212991081725468823149427749085044937680252842631342401,898207642114713801079119398195236321701768897755393440266440076528176443053866658099550491654202918545814,898207642114713798592381480672567348656162407470721348640145095824028177929514015957675828942341966768608,898207642114713798592381725233601890975560119566682364272233146021206911121507550105290560009307745790458,898207095201810431806486671259237984062891453586385483505641989093630506224680477480419708597635192564219,938635765005396847922747721886601626960662470309786106543777336186130913046879187945675396414153422159139048144199215130264778546091932993748970348935752191]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 19338085625132478372198673401813542948208096955464070328136366010641055090049038746052326752566849623425317266765294018249654116775464482106173983085644887277355674991434610814453656048001108657695372166809150047930915549746174142540342991205049894439534630701155018214898692834816692084169898081905374547161317509953335900512006993465398449202737656421980691144059517650348902217917093292894969709015898410651444879440486596042002026758828583063000398995257221656909145490196397643996222346134256045209694256142173905562793631789418390391202388704000457450677407282288575584468953444480287689608949827301381247925492763130989874815089535086647432901552017590193852078373446820824757394841035361638148121559918103455592919908557442350093565807929895293173946963103689507294123203047324991379736866961706907809875460524528091427995505337188725093920769182355766107412954174379541490607515827157328250401569998943315395880764367634925989582365517831359547833061759575821340831123056773039086556729520534612463035136300692001026896862859707539766375667563473122207394477367933411615068969641343201571999948953550316676285068482281807853669302338315992827916567123309477549209337438718669349039130985873540868647135761410148651739911215189536124179521499576548513926238555871190975187067185454195228443850506082169455299968711068679155600485496724704979157372473011042127276680702766591904645101029203224401787542689105266559366148620833339258749666025610338539469600160677207217095189399719188822802521660359288934587377400658656583343434233370962016866112041294913827679767931716227521825320974563045878900504165721312769654069737036261734311206017581031801303879247408721584010153923534132497578190853526424510395891677425801475990232837574327634103003208063648591331426501571714556053376350748228857428125211476451166339156750623413458897791453698143983116049274852268671669990915827077823253320966133899201261799264991189240527566108672701336749351066616033935800674961417809474096594039732480104253051557978237014731905915063076770054659661197617175445383736543828502191600735265531927964463191332970642670048186918879606597439682147970805991589487213388548192347798928983487881712283995434867210046474070029332110895874113474653751579807460194685394925779495179687543606331902106461346565353936324055117648423280301416821546300185947202985798532830487281266959775851119094420925004417921670584151342794752217232282270226695207792256962760377529138840849069793759945505974461807039777845200221819827914954271230639164960643140436773818183447035457931099222579758476582483203300317049744481768188946177861934907152487360154097111934406586639750554448716235732710208208416236658966218852330558419169491644740599858447962378933101609792684471766740448016035067214378385750045634400357788533137539768312)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1633829188361797481423285119052230555212902715695937252462486773282817663212220753490628160074,8000292136370451080625186228433535842823341493136401004650937992667449836521451399926007531095911160023722572,2308641085631078129429254663285999081368141,38182514079275919992080821021615272273781311962584630872999509152354366594843805772458913893621127779729012795982,38182514079275919992080821021615272273781311962584631877605529975754905163101133339007336176338983622011152083536,21156353386433832176714490749304535199787873541698784105795557654472349163010745669191596425622744583280548002015773777308244,26937743871005939483166649992391253,135892063631783834130001605065777568687382379403848012013233385388349153630108466296078427703121914465,5009569941119397829469258214166340538067524238871751793748793407485721412465017179087505200441147163418929767,22149282682604647735483952634833513,42593822820947485648512517830519533,7405898504720869428901155157201012040266968443713717644172,1780495778657917533103390127014620773647153876202937753421229679832339875959968765413940276178,9112354639218024803029508282936768479098690002267812432278608431088402845473231312564698814196691,5715957950934263858764547077976806322186373048662234330196162111450077,336186848545617995416946619446983120743625468560521465205253372181079550820036451116553230255820328121183625396988896,5009569941119397829469258214166340538067524238871751793748793407441000140015694535702021816761429224369269733,69453588510943374530801926088682907206198543629678434099170724053449548699082311951632116410308733926,336186547877069676700615423077352407166703622649182346739450802525352390751087430446398792388277743081584772461472759,5009569941119397829484675780900325302286308011243329845702770165409936485150037150711712209107705207934004218,324944790897280627832787540642886784702097775646541008658201240592991321400323115047707368667415760743649595196179021426816297983]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 235235558381115655619816132534859116779088220683966716111127096647481465644743414923341198661897522910528830481324258322649716506707108943123371590505376032118743167364190225542030423068926965349467321811607990921835752663586141633392345541249430889945904862917267740977929578601895095835360790578684745726515227989368471548234025297631865397654803903898882411394754170840074396423867381727524091569591495487341482146012547032506917107126220697048092378375190583522238208299831312591573872658408183942628428497446789329808491160739482812903055909210198622669361090528816769699096001910440165277676348090853498077561220189020553704681512412379352638653839981483379145997815597937015471397441686257877085761360524945408970862640279865465158229568993556905164521907841170792247209894677603097452453571625385667112111650577988068940593014761199468015026694954290500470589798798827480790635986717804971074309542890129088089766015829067991519171071055900748634331637806206125556379421659067363511209096217982607194097502324285990495732251405301527244787426618251322491267643039260516954441522827117732461774664486516955314350536423509066258460859105576734048080253038170780765251578059204413822295035922488192724305124014644454397902293022151891968816544724178635799225285325041355522801263981475305602756379936554115060703598882825219002550468960565313883700386778319936189087019438696418550817165112052137973410777051948095509637381152848350000215815178295670923379895176341710155615008635153605278990017553948858003795408362273484191822050648889688765660370969672327576539813796452683396741723699551498462153079085272807094886953288836938046517215290225635481536489349913887088566703223254720223031651584903648912005337143106498170416890176097066850535133099547582277095421246560236372299619812974016363009509751931713109021325126927615164448429555698048099191822113583161676815205271484195584090028920042429925416574297866774868875335411377930499345215706354521414050837622802079689588022637700623437099313987382239145847781005974685578109592719321416761062087747945664293622910186181122785630000689112228073910327799875738801145583201971135995703786963412436758423541683265729322943739748199686326844261251239091555997812628824563083181357986123623307548337976676032643200117123636891609303475003935826653343145201255224044505765617076025802046325981715088036668175821138504547437244983648744232801383154670053311219565945601799886826074545596818778202259578384914038004869068476990829409335323966085012743891863827130725152296800094861077335503597129630232056003253941355315272757788419265603711003987392201850719722497568013396750851896791071077034124018638229898479701932835897386720861842067425246899886847607058677548348481798197997917731974281823675265221342947995970238263872194148369964108097424177320109391106479366336249284344151448367942733551360191278661020810879594137649309)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [45397291991281622432986998238623500893394249647013820811110806811242063550815548226314363016863294441747401255983,9112354639218024803029508282936768479098690002267812833762815358791726033591339567826536904109497,135892063631783834676377231004042892669101592574620048473870269801092256120786515835008082966164385237,1229694511864818992617869274974678479207605812227489212912744683460664939442851516552336506195899756686826,41038396957650107019012163290450750617985373740572272328317624342618590750304331036057979103847747120145260195318,10276121474722517635903780792331792840129660972981630559793142243489535609851397076237891777441460420019498495]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 167472962624540679712749356157870339285353751581976163716933359192016678849410709846664334125684314412713347548724703521618061754084990275921658821434371294509616920721146402944314559369572952679412688973989485680759927397032960452761419889384443483610110200170769004666752894474800376827233794427079618638586337831287471605988637131042271308926585582283553600635910366867478855973301533988974946317449955009093076222924298444785378513863061476934959867544870874676811493888156482863333917817166118708130117275500985953245044875089939686309605901328876748491835893795898260117376847849268882672857569474241597039752820286096663360619191923324318654871034250892672286271008997825528329082227881372846832759806175675816395005573964860452539347980452006354114424718001090187989036879541212292073518195658102431839577265238575550667753404868442103941767417165139382907439392645230082746131194133451280822520926041946206865830358490412854322321248125791046034290035302063307808585211903419068569208879238694796246171692891848231512681863447608521995516248148431878119385869378942503228313390253454351191554075566307989983156911546269792960506113350241375111026856758113708231072336089617729336894622798134680588519197862310936919266050375958470453441960936858524940258613295815087571210260348132294811355059330286314816756645307148645318556609085561040913541508081563911455272894133623775935259065774791750546846119623804683841212431441198831967297667975790500371732658378043096563327975508505746392710689264442620333245168640535624247796401350570163327778747240998140710605443243190631756518821357030128632519503026324434278680087690679679566524725122159510500380939046043051356936027523007965552635461703115624196862587165750796900538621142317298968965534359566834090394374607201686665410549949600490287019073741845562004824601398839002501253939003280243301034660143033216908867271338555088447432441310906923004173287811326880439619661379672637860252298874826139250820733655265239609626289936775604950433091225084682558130281012543171474737940461314116202055844230999379449024333821667109551913584171270107233521575186308142267060322580712471661732054743762622679697187675678207056521209149763458352737069286697376583338115438002864879244380472367230027764905778443428699541584890811420063037454242571272331929637528611727854651908485197124924355679112838907983142970811870328707967995478751177722800628968089598515354399967402934720612491202014995579224384992323497211313173482851725186602656919942643709951989578084731540448798506528940931070012771466800997529621532324950472644142624454628869335587203390672779516412092381965186439481459114349164048705549281340763728033467147344955277015255489458068057947018436144840060141922950301)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [38182514079275919992080821021615272273781311962584631877605506030146614499492807084862025650367467714788695584487,1112347978420169043338563022819429745983726806917457572299634818248096050472806556707678433000,171958756179495750442732439760186275014929330350628495662007468372730201315505031127949519070489055170166438029840360333304245998,69453588510943372952316751291828536111609195290993067597318748049818350978798341222106065431477464899,568963797081648123161682905698917091522399162776101053254693613968673095540759274260758894017621113548629,36666525482328886150163341348570981890814048893815522573243640348812619606,69453588510943374409385120324574840273730366549817019813420973843676703792009856983841100981105438579,591068576128544780360652804374825086299490539896601616884229211736011620349122039212537109987278111058082840019316596,1329276535265228514867773645403570458465196986893427363790621450368910092020708587297189039179668055441560443191239603519320109325675468490387317,5084326562248217641290427983328325184010931682220092193783359739813399865241927907532520142171720325054219323873317629832,568963797815975158644947796459758940741430922349077733450663027753448959410548972754702563092692306341886,40891873363220765341790477348548607]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 35354617844914322291442280917062165312884294753966254357860985855523634627704287336367126894585118621169983088704220357248672901916785113604861913125847950290644825533256790201975139751516589008976969246423596685924092333736066422418186144704312171501473732910791561023936398467102647648874939714305696612592146546267900436331266159017963595462789918695559977532644137538015655893250920575384259490299002097293976489372562340571022484506598331214278164926425305764846451666464912586215524681136998490435545787224176756831914297165579195549471658193707252461655398591649079548685895055617401361026733552604257575415488698801619847383090522263539320561248213972739053960019319345361900020935301804390608856121801160716026081937619632990476991898645691213195047312381540087249807875079839801413675048292878718186727591361386454837089184054739886755732871610398864048553327959915439495455480160038080361586469744446237151733247844286361318866259857984106571070599800762707376796271498149143509526876442137124766904764375864707616033570210666998539073233283765967578236281477034046357380394614189270811436102627844846894921004703309409747208322729703907768293583176431937155889642402141450429520235408663059457967411400000294767326644837263533657574632048177526007557441766804595802620339452789625859961665981725567359142601076713906757216775446669897669875984784792304798113889883589522978059258676596898522084946908886346819422438278148545845979043674826379470258940361832367420428186603654574267007148111616771669491456611349628041754393203893974338445312131410765092346776341040889300185988013762377988406078657725233626389069305247734975857706823332107737191165829976099490479402655740253696268083162511987519760247811911065059142780812288475968135255174482542708509699821968929363193987205374060807159836897001045545276897455836384464047749582017311696871455407599448580811813154508047748480475310904622868735749946087742173923782797551919864842667384457155389428409454143131624235933955989212653711857593178549641432352665006835606619294990874206175198042224381532443455639800552198286766458652500923370132273833746300579477688898847331691100462128345561127275089600926192517354232693468202847449281716869112821471592626817752086537827529374237037228293951381922427142163879495742492861994882464804752414342191785203677450905268074807350087523452296630101125523433347692959283888099503564018977510900304075552175740353149097878605616362325107016914872915573264614715651177617588423004293590804236514955344810553557592374140159802192378720701417979200308747454510540749427645649053795257839052661802671782111983535995948720104201816764479822515581770505325898472927611915588980735018418234270960549335060929996972903539427002410533364656396487085156808569224997808466608800272)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [8478221253777267383958144570870952181851851385475710426442989971151941380860578245086793114431526,1568534717457428492554578770783996843954052052998533159,250676654537197954960334407359862080273970244046881486786444063130745858486240921634222120,4660951425692861433088650268823477682174914994959032783329783217815048092701989768351111004694387514128052265,38182514079275920859862224494414538714031796422849980403090686392906127093102878473159083229254529271797282615338,38182514079275919992093045227616194366364114159069520488419908469520776383386787651392518055040913380004044320811,568963797081648111225378826582659368001548763982262433510484965929326842373640803143902059234823537537068,568963797081648124156329378518490927999867552693727933876711182622503966362592596323694356578026815336493,35534320707622039817369233358861002779071785008353408480476424639932386041707816380646523703168332659274184125590092552187950,4660951425692861433088650390269934363311176058039088368709131636661900901276985898238479490823945346277814319,568963797081648124156329378518490927999867551287657145150094691523287135564075319116766737018083084447792,4660951425692861429014578437600962190774284681220532913861727223114471145266247644855032166671494783015432241,4660951425692861327158303347365145542668687474542693855317893571822313687206216829067173541255612342661656626,38182514079275919992080821021979537532363928264798725834612297873354575487334037603549900996348381462729142153267,4660951425692861327158303347365145542668687474542693855317893571822313687206135699428758196542010822938964020,4660951425692861327158303347365145542668687474542693855317893937197723019931865250349966375612765736653664309,568963797081648111225378826582659368001548763982262433510485055154091026270280236746674584538818606641206,38182514079275919992080821021615272285541887791453748062764184140368393725593328263718285649965976306687485784119,38182514110632894630506090394569153623438847900958673340038118709318668087621396269153742815655421955537601933369,38182514079275919992088971155785008907055367565604010837989947349738197474933022021351834570378741151231595622459,568963797081648111225378826582659368001548763982262433510485055154091026270280236746674674630605047705660,312791155337428343683991330834038203780111594939550241273966950910700721085119209795459521209283833770838039164203069,4660951425692861327159795560011737953013316905423627266012027167924396667397426115108143594525921711516397630,4660951425692861433101083896138999203743294877875051007356403868458330636868517771494773108634571069305499713,568963797081648111225378826582659368001548763982262433510485055154091026270280236746674584554214453784642,69453588510943374530801926088682907206198543629678434099170724053449548699082311951632116410308735043,5003421929948979708330427626066773755745379016148534498866664137942274781015682150706697385129211532956729419004893048901,8478221253777267206093353429178288102173041760657167934037520973821384342464839735350635113066566,568963797081648111225500273043863301558976386108433358588470301333265277358109042940821955804259843944519,4660951425692861433088650450978337245365209524274281678551252598195324817069545865009369412832496392998072392,2351428351841746557820441129650272849542943277318237562958530922551182046921652021471840436697627983055003260848086770795847128035401,568963797081648111225378826582659368001548763982262433510484965929326842373640803143164027333492477112394,38182514079275920859862224494414538714031796422854916113342679712928568012412302127567128775113858683633924157515,4660951425692861327159298236775332689720651518643130680874779096036400515224359498794244293880408483161026636,4660951425692861327158303347365145542668687474542693855317893571822313687206216829067172803223697815582650445,4660951425692861433088650450978337245365209524272473824199629843021557366917888582682932570538927107239686222,4660951425692861429014578437600962190222118000366584201657503749877468628980681250075091776617372834712367183,4660951425692861327159795560011742476362806899245973811649205883816671425645992103113716863118064002292363344,523346077309943452958940912446374278280010790635105228190890912133988174561616503789746205525192485518131954429571153,171958756209758960290782097857234835110073519932704331591564682356664375489758186886481180351783922784300476087893597123785109586,1166976464263199901006021442409059334276172605058807707432674287568431246986048524701969602846357725491286,65538393181152750258773162602080017746448257984851738715892419259941374530865409946801126270616504916440757940313,38182514079275919992080821021615272285541887791453748062764211079862877686325118896185002841421152648338417496407,568963797081648123161682905698917091522420555138913336763662889727893497463994089752090215694618167718291,2024940095818018809986826691226831162134784647279797012584625739558858872766781401077840458133,312791155392479034898135253736719256875243502813602208933415963234520153619765678430658767579991829819111494696153494,568963797081648111225378826582659367826302527823815224731050833784090846883037263640015140876268985233817,3742630126797586357642650113488540024503417222131544951361541767905956874432197020,69453588600580915815080215818086243208515643851603071564885229842861599603192692599054918654625952158,220669048507003593295762152245472833951,27436385089939841069437708716254946073246138503849719731671619183798966549767234324134655367278836524013399356436378827207075,568963797081648111225378826582659368001548763982262433510485055154091026270280236746674620587409519260072,69453588600580915815080193201449908628327583965557489308757933630459000793340139724590004989054792117,170161387157173929477916655443632402870,568963797815958862357137172445924881975463676532988942494930181806306630934871878965227720866462624231887,4660951431708335000429665834701705902045584511915306095553415187320420030821107227594032647945107197879497212,35121160727126481032320918975191865146204857463879214683832534819547822409900392182608654303935906522167879785335745757164031]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 171841339356822663868309540799493836162821525863049045451147100620122425322880714413707595415508812977658543286373976260387200521366523079536844868836955721142911879096521387910206691052097214550246537582766254243406788476277846388102086307741213480213124164183251682661813992624454813511949866258418260207856903308633340772172031988189300089223157362031564966873816511267145317726000143364231189658992906440979153454628689189167173434050383309558490718239294538387771045210209787404278345063985574208393792687335794747208740348094701283582918161680202341603830063506379660664101590216236246471518263357101517089561860939469107465985164939886770381647512262010876280087558331092677028145120747744546906124754845996136641387912545476798936641572436816643104441551268870192397740746048199285190601388828307740547678319404859468938179725530546558993328169605590901393320097245882419411291814301245575765947256926789581180252834573249695629516296154225526703841641925561902350464971546620475526347847866854385073118442934034766521727553376766608613693577593120584879302732836639940571957685903220951397169033423501913327312296677710486138703972868301507683498371759518461667404008238091318247151841281984514295677370522289028517878157792551821984017896119163600178042161523966050304052256156925958314612595178449618305705961452335664863943415767818116536081204668043327504630018389964990416583299494002444177480945580939203339502975979244053367614196132662949953869110439558704942985315607986821151158981227181456033098958937832829090005783794224212358120644281118516770778284232550686616228739802344028901744918715924878646353933473968911735127708374974073569360811269559610414971837921547790679646770224354829372774380624376857928839701310915999568643203119241361766990006714027205665763083666471417837692469803849292769756621647656756512943065806409069282225299661438832238680478383609878314573951253364154196897908984711244772129544277684450128532856631120054037778119469806454994011948033853932877114600726672353383061240486587670640429193396746061118303125792890744590114866463800033782616730347052515480004858816934376298004994432678523923881317115065777630658283169931568813930040091905265200259561516638136590211900878315998067569274533761736552855648611383421942406370379936740141887745712995543815305081809955477507710580065230793455360702858473700410460850938294391685471812269303493501802787076492585362092484100172683317062612899331934275842100711720107234505114131112551504617446265088782216248312317665362281949082038919582721677285280225804964178507175336008032796787130401994977155676915164242664264699315364816607605902157302646155959987877795972533846226679101382037458469571760519471860995877453444921876865084034226612751263865877200837244348435017716130302229918545366007846378053468208844842326733580260704626203012768549332206231270584617567107652503521539603717171352014130793380827511125250554324730436307580193658345797221427954514030173078173715740372777718474751558474058169828296409080)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [8478221264719350075083031396661365799356394485139955330980650644880199964121359509993472886158174,4337685633254643532393705244001587253304616787216898983346037264530507442645656677091284173369130150387659432575904101220,14185323849531036181218320912818032808123103619822911247895101692503817374015626053631378563642331,38483182627596004589929172087745329347647158325688649564783708100860754806184447100490697220814683967362059842524,38483182627596004589929174574483054184137567369552977513296067987250403578107109239822494892072251157339311289309,522115065284854445567220440533758336283861835979362730655164376386810397026403396414882424053541205529576947413267423,573444107586085860275020115347424446143914767900241627626570004808494464844167318797951778033548428162016,4697654129345215395893955191333742760978233280698022523888280617727509635171926985609793038628207692968211425,573444107586085863756282770209598561351424775490760970087100440429202784641012938704160420495849307616226,69453588567981377546824016394988017653666503344238337460880393587878595802808158779393920319942144995,4697654129345215379595180642925606886710435672587939836785116181150291401249215742296052639270968115484275684,312791155594315872084230310938249231574042541913942757261634644770013358052336111759513148944484549667023307694781413,4697654129345215395893457868097332974556987724477973778693060251771979057388681118679705502858529566565184486,4697654129345215391817396500932523404321109803044209146384901414644255932218905759004833896157837863053013991,568963797548923816219449161657347106189674184713609960692043275301348930548543255507025928682350477161448,4660951429520783902469729110782165005079173981438590532823611172374307637376683005348424918774782817151857641,4697654129345215359223825140171400898609479553393391193808703030650294531457138311972494802260629118796280810,38483182627596004523142909571964345443987873489630260987344951213943389623199804507625319546310880685023297647595,38182514079275919992080821021615272273781311962584631877605529974658511277154594411636301364779028346348654146541,522114764616355400415265107996199155466411497908409690566153229956611685435468849657548786377301433403115454362399727,591068576128544786375659087864693001441313011249330908937875061174077896006025043110748705542871166790013970995590128,4660951431161555722552342195628353225590458716330302004596812244398957500355483699181216756910640410211562483,157122042436476214427799390807136096295095394284532,38483182627596004523163280927406020700648006027466912728122300839683758590733684698918871606706802544563510686709,1419778842146188027266603779802030386688167157639887669238853642879169415736427441196580282528852688112534494894799215587934238520314,4660951425692861433088650268823473158825424989617149902074809081376431821407040036164452457933003589796606971,38182514079275920859862223997091302303340528570306135189726139460700929152218115158428436376032173732395713934333,4660951429520617020326445134076299451486747553661573126726725307476831071473531726536653221964636327273149438,568963797548903444862428815953119364482028079822955831500084966345816773556993406106729925333493586441215]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1574551962687052426141638802439383066271312309690247057389780864778408473885516834559296958279105649551376449946202009808953224062630867955417063882890113490072128279380808883926696793638741534039957793126562781295381128894922451957544935199572196584403068721602166398466042332975012868368174173182469616076275577136485019193856872830283791163837830989294249171758677010003596149128661507423949541854377971716281566435087359036233364876664461201304698011152452347685600454520132482737149298725055437362246685511032380782618924196161375122078309834165914348063297365047506730786844325342519235187260603934282063339852207878313226568924893342422307386745360411616272528826644609158023390991686498395313790369598472844727082902973621784041039213882017849547960464793112950135480720466495964558538910992187764204002244440441067194986383346006422438858904583744208699732561970555871279306670417326360810712313524252276455460755994002991303965509175456411811727239411031265081847831073263212869015481868750112996451906623589441123546602713903150400532121979931703762586567313911207928830505661688647382020652482589708992697307683405577497088545038938578570822818602705850147242177551943879856292200939556695232610911784318222373948702266848328746244675713480034998192273676547872548392059934975012367310160544214392979742892676744680712771950732591369134166502501122743111350752150752646773321257408715937895782961620545991680356858453515967724397151461590631953252778290445442869467785169340656869453272022101631270318524308819095995134119302035452889560047971831754670682548707747971754779537037705592502724687954083392856022371083269161745325674941460671788103934055238926483515816231271884811978407051937684080957122804344814275972160250241290689563976819392740365035589825990226778066687732399583155526649193659567190128902173426247739290709456644428783931372318118691178431122004203721764136654497715541058767894849921185338990465470302835923410636580231195242942734727108783271567703075377526713470757692745863062684265434155304147070612999046293823956318788457283697744552663954172254476135997808651858102790965867147753113533794534422842175775633349086728416013608141444866691524919007624972326421070871288589279590368261583777068982332068256087696876859190592409124453640248078228768891146832931283598188607827338634486293042039581446458642386452244231672288172189467819717720203422945998601291628725794873879909460274344738651269321614108719059200939818953032579070040946113242514141309776332972238263678341197000201359686895194309171147896156600982607883436766564985496907373598296718203932415827692216657728653025027738745834188549003555132325091076096843039239019846297319989364764154427653274369104895696057932716529033262333278510905721113693943566720821306136191705658435752395244642947648543938388539125967627080517079659790124217205411326996960209922180600542983613637469042601)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [86755041277047663859032632106418171860707709609861216807112048942284674076277332122461747160810869424080057104860352249889446365047110972183088902288389,72151925796941501976124067758994272103126316422327825144274095533657344977870842372316779197299972602113082635270,1677031148742571843706129690780564124742663,4660951425692861327159298236775332689720651512060308884476134175739414742288545876655697849017613887117308936,76360514105272211220626409297536966182860452261400322315401109756307442024814552170729711204774616236402843694090,9247959863779554453267680491325115828770993218923623333376201561067938197804660772375260663097309377689924620,3046560694210987405196292307699212829530577126755872862730391994157406726825846463785015507996484747481261102971805086735,69453588567981377546683205072402266172121563780794169187897167013145482873984117337792470765461943318,529502640778161447309630107436074379659382435294780398275703036038052569032566096341032164471878851636884793087603806,8478221253777267206099686250958942945693325115490323215260085516279038692445699586167643368961208,31072192918286208363673242910435186792302364267565769400441098285848380847919923606517589777495361542371568639406735664198843,254543404386600618915211205922285050202540968079898782928413477169190677666014307340957524461857754032188633651324400497980454086,2562385144975188253885523998611204152321994772334820691067486830942372905683195086084651619168002176114993619918928327889,27098557110553226147544162929947860,19807763923186488701383812064063438593617740804974071647362328227238229288509890884856190022423332486857643648372200120422618746560034009,19554471370042137145224853465019610,206045106109536523764708138832599299292,14766762926548308203449224148399327,4660951425692861327158303347365145541233070307934502322470959186613435997663445047758257649680111957040018660,38483182627596004222761563115142497513860748583376226616811323897165326500719686930251922363777018858692218565870,20991059107636591832370861554838236707772646476160196727485923139241232241749385163105150646690083393103003184210260791506165,774433390934532284003855203643816506547854256304965054215511662114388506778590907490863680059886924955297909886910634375978846249331684355978528,568963797548903444864310843142326489020430793611059280069523086836546009137073874837665925640246360388959,20991059121181031462390419482118401911022997075960250932022078831391391331317007172942553466024055554956088022488611536614773,20991059121181031462390419481851387228282425750190525492715916402023409904051750010613316791988640683186240266173463541167506,568963797548903444862428815953119364482005040147682835302452936283750446206590380652068500056722194412964,312791155557608694957431622312723803848377614860310929367589277738825735428440243280552778796557601516922764999636393,4660951429520617020313016860287953833836774015099309588650011243649043071629392895316542756987954162831570409,171958756320715009739920664386441869027193278613532545661441963591814348377533254525565583777143039464077100192542408623544972799]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 48016578702189938924897956854476715464578585718055627166454379131183057813256350833424892819920028266230396028208391611342517215115083059617863137146388678929478481181871330265521117196120751007245511407642558886420609088727657696291671578276553596520242859001220012315601052748108359270559403575391992324327080950099283087726198350718105895942997309593653809749355477789530927340557933656980640915981277012659320380421505600389384948880834122949164946173117186223732001574965187485280459967968714705491844671860508555616593531876379132420434563388674898891289899031821198363671990121985110858520480055701742753406184640137089127842058377580259721680171590451451647257271129487142654057346339956647263462127876568619893590831236194525177786650433572454080366872399065686208032903690056510920403851407781253010406171696653717699366137663395176192112188275882218175841733372924153629083464539186719131218197858969766308749402765211424547054609380931559417435061073826644139483955959712417702721964867512014691498698253808059130350436080589940159599336714083624329804443190105400765348312873138457364413499484552315918462314124194247385722980573739374345032635100573801706835711533172202360893861704957071576018138055989527384939897235259446429409421425802603915485326422884660715376189640259460277219703370452721086572529718370746015006796821080507762245196804861137980541824542308400712421528868119377554798922296103367481762219524014242300038095845865122803536910994319828371894094643276833145257049472944114798496046965217441725382833795549266661170653038376011974051282801126875985363998999468218620451021632377439842314853631788712878980765184623918644820308312338478614073986113895409746627236852855472305428558827952355045124670275401643259425998450733402075949471206926790988621058326380748833312424086601394554882593183155479057764287542320864587456675758296293814235964681207391296124914811712339025680455091874489327358268404179281065727852170320461897334531888626969479055591343916029719982799523241607776484770043659118478081778215526982400357357180617212097675913791728902864125049630421759236761674194182952381837152145411236801107615900189412409244746428077650495884751002353336150887966139516502872930179641931286544311750835016818541777612897628366927515062493425789604913697711586259097962418690983110829914574775100264011655758462720037327450377671232278692159008949586445513426873907823017134418295973915643788449619910752398015345323287580182146802978803630698379722399971406234957100999441510721268867675288269049505489338049296456647214151106931368806972374181662271527956244191657641045530330103437278949904894869236718735427213127574545341792297745134359311346089339656829276811987175606850604862224464158378551289720795328842230216122080160139935757701550067653003178202653227328591074311673948760460967941347507467751153500860543820835278537151121187032962850)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [581529036347038422503896988,5602100639925887642456060705553618471610102737719262018845160012726589076996257123710461010494364778165368343131134599687436503805041871739514214391402322835361,8478221260739914251304102181689729757338837387378257637609599462518845477625928940387992363710370,568963797081648111225378826582659368001548763982262433510485055154091026270290140266988939658405731219365,1802583365057166528735990626215,69453588531314729972662455519570243780753761218145399970832528228002668012240293537764796624657299368,976598161178033579177879178268340658335574799452974661994211758180158784646459698816181924174208065189802,8000292136371185334322895825389931746576171884565250262250546586947913288265426736475852781640443212106676139,536890516939992131396158883461110950295845061644147669229849368531537619393595793364848916400871594895316343763089324,379282492154376138338177870305397709707092264503002043725542455327547010305142032721129130147927433479928082438666157,536890516939992131396158883461110950332902149255138548691759802121529695185968319101409019676704719954789668902516654,379282492154376138338177870305397709707092264503002043725542455327547010305142032721048000509512826798232293433522095,379282492154376138338177870305397709707092264503002043725542455327547010305142032056515231296717859414475028555741104,379282492154376138338177870305397709707092264503002043724738667504440840116936864003426951207505298480271320076629937,46299132343063493449484603308764368860729036194214116665617513123100688490837019531658413394512003102065509382066,379282492154376138338177870305397709707092264503002043725341588072017559702423470319703845951424693286505850788231092,1128900803646213897068887152682257660217350680428035550898557956904181799942706151400314575613968066394037,927979741990753338201778390033101791356776174676293558,2562385144975169901412458685893339441866778134296899014585683575101035550535177660108587693732771499718770456179006093239,3061200655156321280779615250735648618749096662730176902253670489776570499087697228979502151200624033675072676938862652887267119577016,31072192918286208363673242910435186792302364260151456965486982917305337273661946309193084694918931775736698614973941183264697,3792992299595484419393706409965232762732222199725519649107296313057077321700291741182138681538898278197429359198242715578,592774346683,5318293178828810115930768193468,2562385144223471116144262985615344893731876032446866305659085407798628344290300356142286960828166954982383837239638931391,1408686130622429187626864146515445965356189739181433494097095462164748491987639597416731715261591903372408324934475416420039868397506,4660951425692861327158303347365145542668687474542693855317893571822313687206216829067172803223717606791952323,122050195081689038321547648039366624291273690200006,691525556414523753890062488331966782486474,28231289883443666264933752693729133452701658958242749297741442575634481935663425304523,27436385089939841069437708716254946073246138503847909265516017421111258892010500737427342313833482150697203392781365886957516,4660951425692861327158303347365145541233070307932694320996765507355997557855469492348322446700091140275812301,69453588567981377546883301944677523545723371688562785303835171300244787000619350033928633034471487438,69453588510943374591510328970736940672432732554191061800668151500801560560526484264783276352443889615,4892646137836059539611004155856,568963797482153849992389487096302601037294624286112268486770329873851019596537525559876376799672946243537,20991059103942353009541002968948684076640424290493765405123501122662414316843212367621808968325078378826482811592061151721426,4595523598869589429798723434452,11062487351322253089309488979098307658351163349,11330096293040006539402480719261356889400129494,4660951425692861433088650268823477682174914983439496447711987797268712026832581985939041687556630478934095831,1400961865891750084465633453931906457913357092866275288,72151889094243864628509955379719827921806693059594093211238487411728421709795406049067568241507516826393453377497,72151925796941501508868749537507572722459858044340194687798139120958925646104401566614780041927804946513515362266,72151889094243864628509958860982482790313188147269830238984368114921477291229428132315406493623995914127082108891,568963797081648111225500273043863301558969803286636959943550004347492341544486904394377093009663800227804,568963797548903444862428830778126835665322015129022712236530536946261783707484181883646824583330711844829,529502640778161447309630005580794178833752934241147243923212217243522536992247629025601133189329846317217025387247582,69453588502791749666440067733488332016986260686109006839518908310488376234818920934557700888269862879,4115773534356311281453924420750886468832307236226178617326266932018016249069229846518414947437609802868866367470141421536,312791155575956683885385593651954503309720421700553135268910607491487098132764472565138648737035086158778795699582947,253903155390880393044806501478205208549,94535325958626838677045414432786144683090526021879001383746714315781550378773768766643111798676648564980422602285912267914640109572733384678,4660951425692861433088650268823473158825465429537150628034501081899062350853050491881086268791725244943546345,568963797782579990848920053696682900432983494486617922174245439355853838282003344123027219669636870158314,171958756391340643522404178415323683965172440299963311140601505261355439628910086400993176081693506256424686089773895320462276595,3105563370262254324690034572769773365146395910758701342054945727377812311062498912562321395672566329875475393365913145796862542985213,19473232726402968975065963192694783]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 13484500029433354624461329857626055422281592279961250845605086346385013193889220973620784065975663521851464586735392940868955783102639266256086928749307013720844345595769598930183461721465520260270917191055013777735101092498366310131756139919884467574001315068855844829947557949679114480318777661492469887294243196644629435351032879208339128201103515956660957400202919966747169174693904766230752498353481089584241957172167891387708549149574620008062920148050792360691189625833610687639007010233097621226466756599714350686270596263530449919618878371287890314411064850900319961630105231809289110336577315048439212715313688941465251205874259006454701796254929026415655429715205421784784481167135110727901796954617888342845967980652393025775330919567719975713064135209905820312488860891670494429403078955414422962069728881287828510866542904341511065533001506063866573049265860260313226575438521152388484252433087877573598728477139461165612544847869979779442357919705881550948589568316269759478598441570008934791700992941302264014189905702665165694836907302748323224199260161771574291799540060999735201261282751821622067449833421477595118744807151119425555260745900948746652585637983574851610286997079178927311838544979414109866738078353248488027183810741513015553171055898324704791668982131650985103100444279837626221056920883490531960691511797566011837045857249568965070455026729543234326605520438709058592999290206741574417113919799757291486691711161484688423602271183339825481568228976612649408380690431560754870697304010165273221756141468093222634995723274242544486092611992268215268550048355542018345990040104213512239365672533766323762920410023550035587273769064346888836550854084182259369015362909759544804845403434350438420838100178806290449024360469216969677438699580583429781418958741021198038287514255558584332990727650935229167650675211320845241552820687731077779943488347497621815869615050764419001607838677860204908438929503189447420545097057362054035511244853286615582815692671851938111483729035967695006449299232550200942851171257102345261594502671421462875481489762979000408885868377253482259130254173347631555929197789182831980598483673782343121724083747110221438363393225425964786950846977261792758291125670361212048092087754026057639400169231715875339042362203766038349649452787431958164620747194201814023665840358374776714649810367594135136626178433777725441147997994140785633659374782631781361245212107150768192909077317075303263590400477066455840812608259623920245028717080687491907610872269671612915479930165173184175946911483620849252919852787043169275607265150378143939115141842037550311166292369100607507696304509283103392853852522196638304296489053983145509278352746552317645659809865851950981640456959253264948613344684666548101950752700879298656562869128508215908781068698018640377953041652336282087161838193735080567726780216238006420233313742461819388760559638737027967718964819957729363107324589806152346011452878914753119404580544212)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [379097091096466592369388985933810225213152227732222292891561673263634151129314086416262344044478144976764429869523711694232205315,75759250501384472633430338871557677049841773846496086869937215729914207502621990244684160327967135527602678249476,173312846941681962210704881990769667047745830554650973687597430139076226851269680851597046527935712630078743825912057537717450773,568963797081648111225439564640981910120140782240797419011663857285891326147268246450926966757478484785175,69453588567981377546683205072402266172119755877402689490881052615974276089523255780115875161088047131,358910707308770273181355807607877941277,63734712477582446339754041503381556492131409586512496805914775294891660766429312531804608237895688646337176385567,343911065065845551604388895743872642692835072522044059809118074718674071948733145601783328649634651726674272232989175173437569056,72151889094241677377785172367795455419579575438228742854047260346972320882144903963051132287062481841781032990794,312791155722740595307715490556977264810147534262641153070225167009976140005158555850301439594463788794568679492794850,4660951431434461404498152294113893282564692709783332865207487090082321464324616526814773684647250575237429740,38182514126311107825648863593381013770769962678545062630863438852273731999635463310081165204930719663686947027439,1463443195545160297763874949072011378707322437526257203267022212965192571686319728827053861689013839773919304284850552262794983554299603080821247]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 16706094851899329817206123636110536201291476308632926001883675076746439255113587192418740323370864576957909471476155553816843009611051251286283675081023307371047489810823818882551481897635058789331203407132704706541895424937605790691961734393589772392261241096193471871573326736424727342673618344738286756735125377901938190430195685474003180970189232609156126792110014890795721849580950362470097783505861538915764330954997996721564551080598925961251764709542992590259446159254589100298424555477735550598598342314509615582160910228446112694205999857473955824516812621366274387158350933274071575624614645387370992244031775448476437540957190568276548735512311157450207616219237420162257743459707877056436797133767813859618959788751361905251363478972482949523071077015692336065938988873248615950381564083269407341472531141053682703346198952563034218235927064390185430103031643764144147559728952014791404103329744541521527749708768248444673551016698760711259937092217910717879915942838965097853766723755286291149278474475212975381061265024376635614276547178586206723928483005582300182167723871502264031219617748245485785178081965207293460944721939624872213494149515512261191136794708829692405421253091249992719351867860764861700464727624405725988956429694030590567275235595204598730846875158652744508771523705722256661362968250298184919028732778508953312751987870678888867846031832081922361793181607877883146058037686925581631610913546173276046675842080650072270580228790920439669414400482929725772064638903797384639177006936749351174490283887198881642762952025488560608626398137795507340782490796157214855781854015957095904108563054149279069360614324294655087221745460640824686242966877232508875913436406959017517651516752136522092717584276082506193520595372749586774034061000137763419302977227993836013420369870999087692078518386430479123442651799403776723786636541089674415770681194196821812679579876411368945074556111604486772145698528591537693013469206876871680657671518466786345080507235336730304649278504252444551297162531042754000327607733217908274852146727880602705110351402737336204144738962232381573117639402128352023454345607125392025627441535617730243659987242589994929078468224273163449597186520784582889155219324978462301816379158871937768080125153237388360983098595582051301465200116028248231477747280890261051312070589811685208479133331958023531863854102744284006688480407650072195995854294641696819031070902546362327938445844747069132179491634396824834009242060454577922264350672317416680213831870446869048833569305373862405505395917717529660754321255586326986113270749279503879652272059829750347981611967719080895246123127421634449312931389580565104527632746311416589626272233082892169180862543982057357757875431896827054859001448102493939363465939138555052576124094110372857646)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1408686130622429187626864146515445964922301074232348636463165401765288906474707464745202846954401751463274842967004017721869798062676,20991059103942352348966362275413363649283365521315144681111512708413634528306309446234296578608995512576686442840373489416961,620620080775840645785502497244208933830281139448485597779137033824565390680362985406515832409277540549694993610160899,103942739983608235354870661237581451358557115890498090419865553249373687867681023321900014898483441168564960117690611631766455410098461964413705379756816,1034939117892732813243817557272740246871815065452824916806673124434085652805189832709727435586,568963797081648111225378826582659367826302527824035928034177901772520500885516025409519233146872664275779,568963797081648111225378826582659367826304174132111311227022902956151571511471119300362163270042305805131,1841224635652400562510509750710767765356809147379892819575710573259993578139935986705008329386442479511102524556694771100300733430607,559843910274375606804176261242649158230310474522304687230611869037757609633316017892147038222904198692860861286225846005279308560295832720986064614615792469,3349168101799297005546595302277215096831804016582996736506603099519444048926152373331226627702240364931843272385654537111,69453588567981377546683205072402266172119755877402689856256461948700005640456553955486746288911924212,2562385147680947833097042444051005586357047313971462408739495211635571441945682557041856534016512458355732573455149808631,4015982544699185812646675187871477690483098500069672669458054422752127122656354949263385270820514216211089592139901293489833101689779371419688668730932049598860116420049919]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1563661418164336163774325504897647274754665853459519606505170531011789517203399619234689421500951531196975606762173900826621144556731945629818726298131199342551569821052050105417967943472868239138383586301441130496743000548055873034503088498115036387442675922241560579569469502470181662733096170604290097353057984957337444214253974320659375110753163523959712682767947705107014899593886825318443169838343601004424453223602820687410323333078177179674173082784999799079523552019489490849124973973792875268520924425397411848672510045663339428891693835447611498636833676989135686689631969408491625025133970862123316736597393584130676125427655231119658562669593550694365414873641603062860249486223457080021818887364497296409182085451945315765768113422306056193368859819389836761586799119928220911537697887804838045527525065848455389140286548119612386888814176401445993483357958842241489763361227646473408201473375198493911558645155247067622061239829593155500382601989283736924318708882769025846257298210501513098884495506820859263569397305020029074928806383359485312892635827351841984514422016026798991413651219826530669032683494097062886301982067438859572263422568048436754434762613472592495196939956638507496000150108223720800132999812120906143882378934776132480697402947992259444401791929386900684591191195692971492638725347306025433685336346244465740201360626597263502483622075392772023653210715871994042854371118958827115051402300311378366407099253824830821406388605236364989018027828548907339682055177944469244362397983938260242016024802434057409844236115112805330344478672098574674358218708874857956454678429994635799331368651415354280233251783560761048824285547841746397363457689838493992036038653588873119938210188552436010443713801174247819787155022618950458253389978912575224048322068026124841291183347879157619222760542744667547460304222402897142052099884157575437197381030971678823328938557258154363925425285968505065362475359944640113669703454596559108805291660077536738995262368649660212053886378889976620065671896132278913561047945611359984293397555460693477994158119447131204500611649013473377923144026170155009026838755139823008718118201477138070505699600832897912095812029986178478902398844408023274810316544069979452687259164445501549938329450663409225084630768370976102811671473796433815088865262234788441036846104447689291134379399397522300915618858521912266848391887250508902898543540365001596891884336868326055203286724254646716671792660491683253360860811304410510932150707144046680521947735813890264985163125082354178300673536705286215306197835727983390066126602040381975926712492761898981098196883691153293453034297790547252265661340838114942625158206086986978848916653620444735428903555255813896449147333819517234471090070270828738222629392320959206483577442330747077214138701053097041170011766676886396176)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [8478221260739914251304102181689729757338837387378257637609599462518845481252706399231879887830132,312791155722769712537611636165864571013387308611560998177104160022335472394557123973132046584080270597677671610694923,8478221253777267206093353429178288099561669347045052196949215431396709234529789332689577614359942,8478221253777267206093353429178288099561669347045052196938323736550111488929367614420078150401515,313296936890772993771291750877873783931613317198223940300337412936598029532659379776095311430820664679335830778450528097202120603589018226243165155665602706902133882367]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 40913745082856951402247451892343432728241838460198647628420170108113328238234621565623243637484357164556876060323304718368047616211881231550626466682661917672062551748784590137230751929853388841097411459891836201847020292613446213058300466507010580100660838312060667148845503056091623326406000332816815797826667206207932290223344380563827092097712598600562651542500323082909778896274982114268602892470860416721428728494497334358981439474105721209890414508120286008362647525307869972722485862255262915948014893893093930957329448963413988665025386857612912098413435689479424974919428369786569142113984663846454416226191037471547098760641781905143860221786617991612159351868139323959220522870550394935689747544067963857565678829008141844838007119391148971878069389915660626334294365547455685623774700543693898637153706135485538962297581334506900804175881085063425076075776261140290271375891276888777174495327142589609988796488826755157149768046003558460311840306126821146640865459747421462505296391851492968111188219928561699178459551626298467462582992743585557853713481327001880525304654971800405174505033360646759136346975610966021025591783632980881965396213053217714569575839979293726069834128630786142239414443578313296911740164179382396937683937673461238857056699079018181365690178225023430179627370883522973035669895237524575861741135349733894952472737068194113903340832094511658723391988004877224937628941305085569508150655051161325121148593657794451428604578844179805206034315543635731368500198340585218857227351564046343546547222239190228074903790727530217054910254195537475936605713496782985726977189403981022587581358410946954472537847317741097108411577788301458511459688928638366210286750461126404392065432483732839758882635703887976436785530127144400342061613627288284723675079229142451354167083862304016871189078514954129402276957395830553938519764396514469192912326727206760768581195034616456733760435276923762618901723320565045534480606896476304742412156935433239940098566055118716558235352251266378205370063975883719371975498438525578198099039594472805464374284822571376781405342786211135271369149092209032481089605051840155061963992209499475268924330383331397757741535014433967177192343290707229723429023227642961170743429084074802978027681892610509212674471800691017319460449681831568916915136053180474214602676850664506175995084838816450862131980343999151427723265901383236670802652224867400920876759048654085523436837080128667418756356606420500597187906920258619370278512603562029086770570400981048561733484558120959543499045061342185101629548301083185110065705803556629555839895476573161139040273941469342765572237403094122915791785657805972776244515470163548142443785646985672569016818568)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [126335341539640235991676947909270049625063975856379452302132900603860802024715131543469753]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 186 s23 15872 (Replay.Compact.unpack 186 15872 163497164717234659569877246217351980617349291618791931181208492553905668560663415357124302949640187372526472990473025604703332942428492164062517933361473866154788563123056281693823684453577067170789927377537762896149083297939617635154123119163400932067550232927257459806074754369346855856806432150967464031577473899514215958394092513051222581818194163608065271752752022896988846009747348273228180667396728834185978237787952534456557099976465398525389286510265923689859109805702298622363342892952418305112526494242139613179908116129344769345783385970690639650083194695544207636138363300622135614063305154397511265675155245032769380395167146839504561057444505309682990445103719989917870508968408989172433016103178346888712700193783101813699565583706116859022284083327523671114412126377261371516808737000173242809707629281919081817078091907838919741633990049394026199807759735679536952194668505035114724195179693099013065177945031907340504373696642441578318823567817612628789400160515395903215334083530652)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634391880183494429748152200887531509761504039953338896482312 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))) 16057
  rw [show get s24 16057 = 32566525367594646634391880183494429748152200887531509761504039953338896482312 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634391880183494429748152200887531509761504039953338896482312)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634391880183494429748152200887531509761504039953338896482312 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634391880183494429748152200887531509761504039953338896482312 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=73 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=182 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b38,b49,b56,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j10.mpr trivial)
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))) (.fork (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39035280089091)) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4260103) (leaf 13745036271623)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 653673446877058986332691415044) (leaf 653673446877058981934644903940))) (.fork (leaf 18143619719177) (.fork (leaf 4227337) (leaf 14844279480323))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 20, 36, 68] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 663578176264681548157429039108)))) (.fork (.fork (leaf 4243725) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 43433863553039) (leaf 25840603750407)) (.fork (leaf 43433863667727) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)))) (.fork (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 9346855575561) (.fork (leaf 79715733987337) (leaf 79720028971023))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 79715733970953) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))) (.fork (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908))) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 31339638366229) (leaf 48933971894293))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227349) (leaf 4325653)) (.fork (leaf 4342037) (.fork (leaf 4374805) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 31339772583959))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106112023) (leaf 65426780774423)) (.fork (leaf 48929945329673) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4374809) (.fork (leaf 85216110829595) (leaf 698225385127853240133640929290))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 18143888236565) (leaf 51129505521691)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 708149458509379421723259224078))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 53328528793617)))) (.fork (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 53328528777241))) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053))) (.fork (leaf 55528894341157) (.fork (leaf 723006552590849304252500951044) (leaf 4276517))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540137479)) (.fork (leaf 727958917284696616160911966214) (.fork (leaf 34638307647527) (leaf 4210983)))) (.fork (.fork (leaf 4358439) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4210987) (leaf 4292907))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [27, 3, 51] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111044505643) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637)))) (.fork (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4243757)))) (.fork (.fork (leaf 4358445) (.fork (leaf 61026049810447) (leaf 61026049777679))) (.fork (leaf 61027123585039) (.fork (leaf 96214716899343) (leaf 747768376060085867642511212558))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))) (.fork (.fork (leaf 4210991) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605713))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 98410250559539)))) (.fork (.fork (leaf 31339772813363) (.fork (leaf 64324987412517) (leaf 99513654485013))) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 89] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 18, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 66528305684533) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4374837))) (.fork (leaf 65425170161715) (.fork (leaf 65424633258023) (leaf 65424633258007))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65425170161687) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835412069279418597398) (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)))) (.fork (.fork (leaf 767577832769376733023948816406) (.fork (leaf 35738356228151) (leaf 66528439902263))) (.fork (leaf 4210999) (.fork (leaf 4358455) (leaf 31339772813337))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136281) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524279119897) (leaf 66524816023577))) (.fork (leaf 70926620696633) (.fork (leaf 67624059232283) (leaf 67624193450011))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 68723570860077)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244535))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 34638576148527)))) (.fork (.fork (leaf 34638307647519) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54431396159491) (leaf 802244386511778662864833232900)) (.fork (leaf 4342085) (.fork (leaf 807196751205662003570263212038) (leaf 4342087)))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4292939)) (.fork (leaf 4342091) (.fork (leaf 4391243) (leaf 61029271330831))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 53332689952847) (leaf 62129856716879)))) (.fork (.fork (leaf 62128917192783) (.fork (leaf 53331750412305) (leaf 62127843434513))) (.fork (leaf 62128917192721) (.fork (leaf 831958574674831012416107118608) (leaf 70926084087889))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342097) (leaf 4391249)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 836910939368709852820780105746) (leaf 4211027)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4342099) (leaf 117104230178837))) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 10, 106] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 4227413)) (.fork (leaf 4276565) (.fork (leaf 4342101) (leaf 4391253)))) (.fork (.fork (leaf 65427317907539) (.fork (leaf 65427317907479) (leaf 846815668756404478836625424406))) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332690018391) (leaf 4211031)) (.fork (leaf 48934106603545) (.fork (leaf 66526963769431) (leaf 53332287348761)))) (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 52233044189211))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 53332555817045)))) (.fork (.fork (leaf 68725987057755) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (leaf 68725987057693) (.fork (leaf 68725718556701) (leaf 70926889394269))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332690034767) (leaf 69825498701915)) (.fork (leaf 53332690001999) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 866625127531762202371785605150))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4342111))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690051153)) (.fork (leaf 53332555800657) (.fork (leaf 53332555800609) (leaf 871577492225609515379708264480)))) (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867)))) (.fork (.fork (leaf 4391265) (leaf 124802288099427)) (.fork (leaf 124801751244899) (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 61029942616163) (leaf 65427989127267))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57731273482311) (leaf 65428391780451)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 891386950115555052973120356392))) (.fork (leaf 70926621089897) (.fork (leaf 4227433) (leaf 4276585))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358505) (leaf 67627415068771)) (.fork (leaf 67627146567723) (.fork (leaf 62129722712109) (leaf 68726792478765)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 68726792429613))) (.fork (leaf 62129856929871) (.fork (leaf 62129856929839) (leaf 62129856897103))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438324271)))) (.fork (.fork (leaf 906244044492244896076461097006) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4292975) (.fork (leaf 62129856913489) (leaf 62129856913457))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 24] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129454063665) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)))) (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 40, 24] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 65428794531939) (leaf 67627817787491)))) (.fork (.fork (leaf 64329148555315) (.fork (leaf 67627952005219) (leaf 65428660183123))) (.fork (leaf 65428660183091) (.fork (leaf 67627683438675) (leaf 67627683438643))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159701)) (.fork (leaf 66528306159669) (.fork (leaf 68727329415221) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727329169461) (leaf 70926889590901)) (.fork (leaf 66528440377399) (.fork (leaf 69827109511223) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4358519))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528306077785) (leaf 66528306077753)) (.fork (leaf 66528305946681) (.fork (leaf 66527500640313) (leaf 931005867666333555936184696888)))) (.fork (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 44, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499))) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 68727732068443))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611)))) (.fork (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 68727732084829))) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4391293)))) (.fork (.fork (leaf 4235779) (.fork (leaf 70927023841401) (leaf 70927023808609))) (.fork (leaf 70927023808577) (.fork (leaf 70927023611969) (leaf 70926889590897))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241)))) (.fork (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785))) (.fork (leaf 70926084087873) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 108311090339971))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4538757)))) (.fork (.fork (leaf 4571525) (.fork (leaf 91818415939715) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 109412615250051) (leaf 92918464454791))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)) (.fork (leaf 128106594902153) (.fork (leaf 4456841) (leaf 85221614641283))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 131405532487823) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 88520417992845) (leaf 79724190703633))) (.fork (leaf 114909770817673) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990414902064898750246649168008)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 99516339626117)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 1000319631452557349114944307220) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 90, 106, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 1005271996146377638875499642902) (.fork (leaf 4407703) (leaf 87421711769627)))) (.fork (.fork (leaf 102814874558491) (.fork (leaf 120407060602907) (leaf 102815008776219))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4489627))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 88521223397525) (.fork (leaf 103914654638235) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 4489629) (.fork (leaf 88521357615247) (leaf 105014166282395))) (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 4407711) (leaf 106113677910161))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106113677893777) (leaf 1030033819615609697566438064160)) (.fork (leaf 1030033819615609698665949691936) (.fork (leaf 1030033819615609698666218192928) (leaf 1030033818471898054197563752480)))) (.fork (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4538785))) (.fork (leaf 4571553) (.fork (leaf 124805644050563) (leaf 124805778268291))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 4407719) (leaf 4456871))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571559) (leaf 101716168335497)) (.fork (leaf 128104447402121) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 4424105) (leaf 4456873))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473257) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4555179) (leaf 4571563))) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 95119232573485))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 4555181) (.fork (leaf 96218744414351) (leaf 131403384938639)))) (.fork (.fork (leaf 96218475782191) (.fork (leaf 131404458745903) (leaf 131403384741935))) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 97318524526761)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 133603213615283) (leaf 1074605100974805312646807699506)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4555187) (leaf 4571571))) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465668652625655670014004))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4473269) (.fork (leaf 106115288703145) (leaf 136902151184553)))) (.fork (.fork (leaf 1089462195056333739223231430712) (.fork (leaf 4424121) (leaf 4473273))) (.fork (leaf 102816351084699) (.fork (leaf 138001260109979) (leaf 106115557187757))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 76, 124, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 141304358510783) (.fork (leaf 106115691389089) (leaf 106115557171361))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141300197728417) (leaf 141300197695649)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))) (.fork (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117111747289221) (leaf 1119166712108040132263515553860)) (.fork (leaf 114912724066501) (.fork (leaf 119311307448517) (leaf 121510330736837)))) (.fork (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076506712518494186946630)) (.fork (leaf 114912858284231) (.fork (leaf 119311441666247) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4587975) (leaf 110514274869385))) (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 119310502125705))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912455598217) (leaf 119310502109321)) (.fork (leaf 119311039013001) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))) (.fork (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 4424137) (leaf 4473289))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))) (.fork (.fork (leaf 114912858317003) (.fork (leaf 4489675) (leaf 4538827))) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (.fork (leaf 4587981) (leaf 122609439695047))) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 1143928535577245169356555534414))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (.fork (leaf 4407759) (leaf 114912858317001)))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132505178595473))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 1148880900271092483463989821520)))) (.fork (.fork (leaf 4489681) (.fork (leaf 120410953392339) (leaf 133605092925651))) (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 119311441764563) (leaf 4522451))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117112149942421) (leaf 121510599237781)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629363652716749034520660)))) (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 122609976631495))) (.fork (leaf 1163737994057486516208356474966) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 98, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486)) (.fork (leaf 4407767) (.fork (leaf 119311441764553) (leaf 1168690358751333830316596068440)))) (.fork (.fork (leaf 4473305) (.fork (leaf 4587993) (leaf 138003542139035))) (.fork (leaf 138003407790235) (.fork (leaf 121510733455565) (leaf 1178595087991454503742496538716))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440541) (leaf 122610245099727)) (.fork (leaf 140202699579599) (.fork (leaf 4563499) (leaf 127008962797667)))) (.fork (.fork (leaf 129207986053219) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588003) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108608643239)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 132506789404841) (.fork (leaf 128108608430249) (leaf 132506789388457))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 138004481728715)))) (.fork (.fork (leaf 132507057873069) (.fork (leaf 130307900154029) (leaf 132507057823917))) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 139104127393965))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203907735787) (leaf 140203907735783)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 140203773485231) (.fork (leaf 140203773452495) (leaf 140203773452463))) (.fork (leaf 140203773255855) (.fork (leaf 141304358904047) (leaf 1228113899115946189564484649072))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 134706483716307) (.fork (leaf 134706483716275) (leaf 138005018599603)))) (.fork (.fork (leaf 134706483601589) (.fork (leaf 134705544077493) (leaf 1238016210762704572061983604852))) (.fork (leaf 4424181) (.fork (leaf 4473333) (leaf 4497955))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204713140347) (leaf 140204578857147)) (.fork (leaf 140204578857083) (.fork (leaf 140204578791611) (leaf 140204578791547)))) (.fork (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 141304224719085))) (.fork (leaf 141304224653533) (.fork (leaf 4465183) (leaf 140204310388927))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 118, 110] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (.fork (leaf 141304358969537) (leaf 141304358904001)))) (.fork (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313))) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1351717)))) (.fork (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1450033))) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1548349))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209))) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 32 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))) (.fork (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157))) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 96216998600721) (.fork (leaf 99515533533201) (leaf 137998441078801)))) (.fork (.fork (leaf 138000454344751) (.fork (leaf 138000856997941) (leaf 138003004481621))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 10200743947))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩⟩,⟨(jointC h 4 0 7 0 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10201686040) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560))))) :=
  ⟨⟨⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 0 25 0 (by decide)),⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 1 32 0 (by decide)),⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307)))) (.fork (.fork (leaf 14362001419) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))))) :=
  ⟨⟨⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩,⟨(jointC h 4 0 38 0 (by decide)),⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 42 0 (by decide)),⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩,⟨(jointC h 7 0 8 1 (by decide)),⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816))))) :=
  ⟨⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩⟩,⟨(jointC h 7 0 37 0 (by decide)),⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 10201751576) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 13422977096))) (.fork (leaf 13691412556) (.fork (leaf 13825630286) (leaf 14228283476))))) :=
  ⟨⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 8 1 11 0 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 26 0 (by decide)),⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩,⟨(jointC h 8 1 37 0 (by decide)),⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 105563317338136))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))) :=
  ⟨⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩,⟨(jointC h 11 0 16 0 (by decide)),⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 25 0 (by decide)),⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩⟩,⟨(jointC h 11 0 32 0 (by decide)),⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 131951596797976)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 12885426211))))) :=
  ⟨⟨⟨(jointC h 11 0 37 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩,⟨(jointC h 11 0 41 0 (by decide)),⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩,⟨(jointC h 16 0 26 0 (by decide)),⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12886237248) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 14227767331) (.fork (leaf 14362001443) (leaf 16107044899))))) :=
  ⟨⟨⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩,⟨(jointC h 16 0 35 0 (by decide)),⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 37 0 (by decide)),⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩,⟨(jointC h 16 0 41 0 (by decide)),⟨(jointC h 16 0 42 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16107462768) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))))) :=
  ⟨⟨⟨(jointC h 16 1 55 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131953073193006) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 131953475846196))))) :=
  ⟨⟨⟨(jointC h 22 0 55 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))) (.fork (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846))) (.fork (leaf 131953610063926) (.fork (leaf 12885450816) (leaf 109964048269376))))) :=
  ⟨⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩,⟨(jointC h 26 0 55 0 (by decide)),⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 131954281152576)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) :=
  ⟨⟨⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 35 0 (by decide)),⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩,⟨(jointC h 32 1 37 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (.fork (leaf 112163608428616) (leaf 113263120072776))) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 131954818023496))))) :=
  ⟨⟨⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩,⟨(jointC h 32 0 42 0 (by decide)),⟨(jointC h 32 1 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 55 0 (by decide)),⟨(jointC h 35 0 37 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩,⟨(jointC h 35 0 41 0 (by decide)),⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 131955086458956) (leaf 116562057658446)))) (.fork (.fork (leaf 117661569302606) (.fork (leaf 131955220676686) (leaf 117661971955796))) (.fork (leaf 131955623329876) (.fork (leaf 131955757547606) (leaf 2236427))))) :=
  ⟨⟨⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩,⟨(jointC h 37 0 42 0 (by decide)),⟨(jointC h 37 0 55 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 42 0 (by decide)),⟨(jointC h 38 0 55 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩⟩,⟨(jointC h 41 0 55 0 (by decide)),⟨(jointC h 42 0 55 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236555) (leaf 2301963)) (.fork (leaf 2302091) (.fork (leaf 2531339) (leaf 2629643)))) (.fork (.fork (leaf 2629771) (.fork (leaf 2891787) (leaf 3022859))) (.fork (leaf 3088395) (.fork (leaf 3285003) (leaf 3285131))))) :=
  ⟨⟨⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩,⟨(endpointC h 4 1 11 0 (by decide)),⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3580043) (.fork (leaf 3678219) (leaf 3678347)))) (.fork (.fork (leaf 3743755) (.fork (leaf 3743883) (leaf 3776523))) (.fork (leaf 3776651) (.fork (leaf 4071435) (leaf 4071563))))) :=
  ⟨⟨⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩,⟨(endpointC h 4 1 25 1 (by decide)),⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 35 1 (by decide)),⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩,⟨(endpointC h 4 1 37 1 (by decide)),⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18858770448) (leaf 20737818640)) (.fork (leaf 21543125008) (.fork (leaf 23690608656) (leaf 24764350480)))) (.fork (.fork (leaf 25301221392) (.fork (leaf 25569656848) (leaf 28522446864))) (.fork (leaf 28790882320) (.fork (leaf 29327753232) (leaf 30133059600))))) :=
  ⟨⟨⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),⟨(endpointC h 7 0 47 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 59 0 (by decide)),⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩,⟨(endpointC h 7 0 21 1 (by decide)),⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30669930512) (leaf 30938365968)) (.fork (leaf 31072583696) (.fork (leaf 33354285072) (leaf 2236563)))) (.fork (.fork (leaf 2302099) (leaf 2531475)) (.fork (leaf 2629779) (.fork (leaf 2891923) (leaf 3022995))))) :=
  ⟨⟨⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 37 1 (by decide))⟩,⟨(endpointC h 7 0 38 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩,⟨(endpointC h 8 1 31 0 (by decide)),⟨(endpointC h 8 1 47 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3088531) (leaf 3121299)) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3678355)))) (.fork (.fork (leaf 3776659) (.fork (leaf 3793043) (leaf 3842195))) (.fork (leaf 3858579) (.fork (leaf 4071571) (leaf 18321965080))))) :=
  ⟨⟨⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 37 1 (by decide)),⟨(endpointC h 8 1 38 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩,⟨(endpointC h 8 1 42 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 11 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335231000) (leaf 20737884184)) (.fork (leaf 21543190552) (.fork (leaf 22482714648) (leaf 23690674200)))) (.fork (.fork (leaf 24764416024) (.fork (leaf 25301286936) (leaf 25569722392))) (.fork (leaf 26106593304) (.fork (leaf 26911899672) (leaf 28522512408))))) :=
  ⟨⟨⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 25 0 (by decide))⟩,⟨(endpointC h 11 0 31 0 (by decide)),⟨(endpointC h 11 0 38 0 (by decide)),(endpointC h 11 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 55 0 (by decide)),⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩⟩,⟨(endpointC h 11 0 1 1 (by decide)),⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925165592) (leaf 29327818776)) (.fork (leaf 30133125144) (.fork (leaf 30669996056) (leaf 30938431512)))) (.fork (.fork (leaf 31072649240) (.fork (leaf 31475302424) (leaf 33354350616))) (.fork (leaf 34293874712) (.fork (leaf 2236451) (leaf 2236579))))) :=
  ⟨⟨⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 25 1 (by decide))⟩,⟨(endpointC h 11 0 31 1 (by decide)),⟨(endpointC h 11 0 35 1 (by decide)),(endpointC h 11 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 38 1 (by decide)),⟨(endpointC h 11 0 41 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩⟩,⟨(endpointC h 11 0 62 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2301987) (leaf 2531363)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2891811)))) (.fork (.fork (leaf 3022883) (.fork (leaf 3088419) (leaf 3088547))) (.fork (leaf 3121187) (.fork (leaf 3285027) (leaf 3285155))))) :=
  ⟨⟨⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩⟩,⟨(endpointC h 16 0 61 0 (by decide)),⟨(endpointC h 16 0 7 1 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3481635) (leaf 3481763)) (.fork (leaf 3580067) (.fork (leaf 3678243) (leaf 3678371)))) (.fork (.fork (leaf 3743779) (.fork (leaf 3743907) (leaf 3776547))) (.fork (leaf 3776675) (.fork (leaf 4071459) (leaf 4071587))))) :=
  ⟨⟨⟨(endpointC h 16 0 19 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 35 1 (by decide)),⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩⟩,⟨(endpointC h 16 1 37 1 (by decide)),⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322145326) (leaf 21543370798)) (.fork (leaf 23690854446) (.fork (leaf 24764596270) (leaf 25301467182)))) (.fork (.fork (leaf 25569902638) (.fork (leaf 26912079918) (leaf 28522692654))) (.fork (leaf 30133305390) (.fork (leaf 30670176302) (leaf 30938611758))))) :=
  ⟨⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 47 0 (by decide)),⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 61 0 (by decide)),⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩,⟨(endpointC h 22 0 31 1 (by decide)),⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 18859065396) (.fork (leaf 20335460404) (leaf 21543419956)))) (.fork (.fork (leaf 23019814964) (.fork (leaf 23690903604) (leaf 24764645428))) (.fork (leaf 25301516340) (.fork (leaf 25569951796) (leaf 26912129076))))) :=
  ⟨⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 11 0 (by decide)),⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 42 0 (by decide)),⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩,⟨(endpointC h 25 0 59 0 (by decide)),⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925394996) (leaf 30133354548)) (.fork (leaf 30670225460) (.fork (leaf 30938660916) (leaf 31475531828)))) (.fork (.fork (leaf 33354580020) (leaf 18322210870)) (.fork (leaf 18859081782) (.fork (leaf 20738129974) (leaf 21543436342))))) :=
  ⟨⟨⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩,⟨(endpointC h 25 0 35 1 (by decide)),⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 11 0 (by decide)),⟨(endpointC h 26 0 25 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23690919990) (leaf 24764661814)) (.fork (leaf 25301532726) (.fork (leaf 25569968182) (leaf 26912145462)))) (.fork (.fork (leaf 28522758198) (.fork (leaf 29328064566) (leaf 30133370934))) (.fork (leaf 30670241846) (.fork (leaf 30938677302) (leaf 31072895030))))) :=
  ⟨⟨⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩,⟨(endpointC h 26 0 59 0 (by decide)),⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 19 1 (by decide)),⟨(endpointC h 26 0 25 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩,⟨(endpointC h 26 0 35 1 (by decide)),⟨(endpointC h 26 0 37 1 (by decide)),(endpointC h 26 0 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31475548214) (leaf 33354596406)) (.fork (leaf 34294120502) (.fork (leaf 18322292800) (leaf 18859163712)))) (.fork (.fork (leaf 20335558720) (.fork (leaf 20738211904) (leaf 21543518272))) (.fork (leaf 23691001920) (.fork (leaf 24764743744) (leaf 25301614656))))) :=
  ⟨⟨⟨(endpointC h 26 0 41 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 62 1 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 22 0 (by decide)),⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩,⟨(endpointC h 31 0 47 0 (by decide)),⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25570050112) (leaf 26106921024)) (.fork (leaf 26912227392) (.fork (leaf 28522840128) (leaf 30133452864)))) (.fork (.fork (leaf 30670323776) (.fork (leaf 30938759232) (leaf 31072976960))) (.fork (leaf 31475630144) (.fork (leaf 33354678336) (leaf 2236483))))) :=
  ⟨⟨⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 1 1 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 35 1 (by decide)),⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩⟩,⟨(endpointC h 31 0 41 1 (by decide)),⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236611) (leaf 2302019)) (.fork (leaf 2302147) (.fork (leaf 2531395) (leaf 2629699)))) (.fork (.fork (leaf 2629827) (.fork (leaf 2744387) (leaf 2793539))) (.fork (leaf 2809923) (.fork (leaf 2891843) (leaf 3022915))))) :=
  ⟨⟨⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩,⟨(endpointC h 32 1 11 0 (by decide)),⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩⟩,⟨(endpointC h 32 0 42 0 (by decide)),⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3088451) (leaf 3088579)) (.fork (leaf 3121219) (.fork (leaf 3186755) (leaf 3285059)))) (.fork (.fork (leaf 3285187) (.fork (leaf 3481667) (leaf 3481795))) (.fork (leaf 3530819) (.fork (leaf 3579971) (leaf 3580099))))) :=
  ⟨⟨⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 59 0 (by decide))⟩,⟨(endpointC h 32 0 61 0 (by decide)),⟨(endpointC h 32 0 1 1 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩,⟨(endpointC h 32 0 22 1 (by decide)),⟨(endpointC h 32 0 25 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743811) (.fork (leaf 3743939) (leaf 3776579)))) (.fork (.fork (leaf 3776707) (.fork (leaf 3792963) (leaf 3842115))) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4186179))))) :=
  ⟨⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 0 35 1 (by decide)),⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 32 0 38 1 (by decide)),(endpointC h 32 0 41 1 (by decide))⟩⟩,⟨(endpointC h 32 0 55 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 0 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322358344) (leaf 18859229256)) (.fork (leaf 20201406536) (.fork (leaf 20335624264) (leaf 20738277448)))) (.fork (.fork (leaf 21543583816) (.fork (leaf 23691067464) (leaf 24764809288))) (.fork (leaf 25301680200) (.fork (leaf 25570115656) (leaf 26912292936))))) :=
  ⟨⟨⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 11 0 (by decide))⟩,⟨(endpointC h 35 0 21 0 (by decide)),⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 31 0 (by decide)),⟨(endpointC h 35 0 47 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩⟩,⟨(endpointC h 35 0 59 0 (by decide)),⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28522905672) (leaf 28791341128)) (.fork (leaf 28925558856) (.fork (leaf 29328212040) (leaf 30133518408)))) (.fork (.fork (leaf 30938824776) (.fork (leaf 31609913416) (leaf 33354743880))) (.fork (leaf 18322391116) (.fork (leaf 18859262028) (leaf 20201439308))))) :=
  ⟨⟨⟨(endpointC h 35 0 19 1 (by decide)),(endpointC h 35 0 21 1 (by decide))⟩,⟨(endpointC h 35 0 22 1 (by decide)),⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 37 1 (by decide)),⟨(endpointC h 35 0 42 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩⟩,⟨(endpointC h 37 0 7 0 (by decide)),⟨(endpointC h 37 0 11 0 (by decide)),(endpointC h 37 0 21 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335657036) (leaf 20738310220)) (.fork (leaf 20872527948) (.fork (leaf 21543616588) (leaf 22483140684)))) (.fork (.fork (leaf 23691100236) (.fork (leaf 24764842060) (leaf 25301712972))) (.fork (leaf 25570148428) (.fork (leaf 26912325708) (leaf 28522938444))))) :=
  ⟨⟨⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩,⟨(endpointC h 37 0 26 0 (by decide)),⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 47 0 (by decide)),⟨(endpointC h 37 0 55 0 (by decide)),(endpointC h 37 0 59 0 (by decide))⟩⟩,⟨(endpointC h 37 0 61 0 (by decide)),⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925591628) (leaf 29328244812)) (.fork (leaf 30133551180) (.fork (leaf 30670422092) (leaf 31073075276)))) (.fork (.fork (leaf 31609946188) (.fork (leaf 33354776652) (leaf 34294300748))) (.fork (leaf 18322407502) (.fork (leaf 18859278414) (leaf 20738326606))))) :=
  ⟨⟨⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩,⟨(endpointC h 37 0 31 1 (by decide)),⟨(endpointC h 37 0 35 1 (by decide)),(endpointC h 37 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 42 1 (by decide)),⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 37 0 62 1 (by decide))⟩⟩,⟨(endpointC h 38 0 7 0 (by decide)),⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543632974) (leaf 23691116622)) (.fork (leaf 24764858446) (.fork (leaf 25301729358) (leaf 25570164814)))) (.fork (.fork (leaf 26912342094) (.fork (leaf 28522954830) (leaf 29328261198))) (.fork (leaf 30133567566) (.fork (leaf 30670438478) (leaf 30938873934))))) :=
  ⟨⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩,⟨(endpointC h 38 0 55 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩⟩,⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 38 0 35 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31475744846) (leaf 33354793038)) (.fork (leaf 18322456660) (.fork (leaf 18859327572) (leaf 21543682132)))) (.fork (.fork (leaf 23691165780) (.fork (leaf 24764907604) (leaf 25301778516))) (.fork (leaf 25570213972) (.fork (leaf 26912391252) (leaf 28523003988))))) :=
  ⟨⟨⟨(endpointC h 38 0 41 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),⟨(endpointC h 41 0 11 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 47 0 (by decide)),⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩⟩,⟨(endpointC h 41 0 61 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29328310356) (leaf 30133616724)) (.fork (leaf 30670487636) (.fork (leaf 30938923092) (leaf 31073140820)))) (.fork (.fork (leaf 33354842196) (.fork (leaf 18322473046) (leaf 18859343958))) (.fork (leaf 21543698518) (.fork (leaf 24764923990) (leaf 26912407638))))) :=
  ⟨⟨⟨(endpointC h 41 0 25 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 35 1 (by decide)),⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 55 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 11 0 (by decide))⟩⟩,⟨(endpointC h 42 0 31 0 (by decide)),⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28523020374) (leaf 30133633110)) (.fork (leaf 30938939478) (.fork (leaf 33354858582) (leaf 18322686064)))) (.fork (.fork (leaf 18859556976) (.fork (leaf 20738605168) (leaf 21543911536))) (.fork (leaf 22886088816) (.fork (leaf 23691395184) (leaf 25302007920))))) :=
  ⟨⟨⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 42 0 37 1 (by decide)),⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 11 0 (by decide)),⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩,⟨(endpointC h 55 0 41 0 (by decide)),⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25570443376) (leaf 26912620656)) (.fork (leaf 28523233392) (.fork (leaf 28925886576) (leaf 29328539760)))) (.fork (.fork (leaf 30133846128) (.fork (leaf 30670717040) (leaf 30939152496))) (.fork (leaf 31073370224) (.fork (leaf 31476023408) (leaf 33355071600))))) :=
  ⟨⟨⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩,⟨(endpointC h 55 0 19 1 (by decide)),⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 31 1 (by decide)),⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩⟩,⟨(endpointC h 55 0 38 1 (by decide)),⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))) (.fork (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))))) (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 39035280089091)) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4260103) (leaf 13745036271623)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 653673446877058986332691415044) (leaf 653673446877058981934644903940))) (.fork (leaf 18143619719177) (.fork (leaf 4227337) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 663578176264681548157429039108)))) (.fork (.fork (leaf 4243725) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 25840603750407)) (.fork (leaf 43433863667727) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)))) (.fork (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 9346855575561) (.fork (leaf 79715733987337) (leaf 79720028971023))))) (.fork (.fork (.fork (leaf 79715733970953) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))) (.fork (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))))) (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908))) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 31339638366229) (leaf 48933971894293))))) (.fork (.fork (.fork (leaf 4227349) (leaf 4325653)) (.fork (leaf 4342037) (.fork (leaf 4374805) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 31339772583959)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48934106112023) (leaf 65426780774423)) (.fork (leaf 48929945329673) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4374809) (.fork (leaf 85216110829595) (leaf 698225385127853240133640929290))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 18143888236565) (leaf 51129505521691)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 708149458509379421723259224078))))) (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 53328528793617)))) (.fork (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 53328528777241))) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053))) (.fork (leaf 55528894341157) (.fork (leaf 723006552590849304252500951044) (leaf 4276517))))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540137479)) (.fork (leaf 727958917284696616160911966214) (.fork (leaf 34638307647527) (leaf 4210983)))) (.fork (.fork (leaf 4358439) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4210987) (leaf 4292907)))))) (.fork (.fork (.fork (.fork (leaf 95111044505643) (leaf 95111849812011)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637)))) (.fork (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253))) (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477))))) (.fork (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 742796666782183246296282071052) (leaf 4243757)))) (.fork (.fork (leaf 4358445) (.fork (leaf 61026049810447) (leaf 61026049777679))) (.fork (leaf 61027123585039) (.fork (leaf 96214716899343) (leaf 747768376060085867642511212558))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)))) (.fork (.fork (leaf 4210991) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 98410250559539)))) (.fork (.fork (leaf 31339772813363) (.fork (leaf 64324987412517) (leaf 99513654485013))) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)))))) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 66528305684533) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4374837))) (.fork (leaf 65425170161715) (.fork (leaf 65424633258023) (leaf 65424633258007))))) (.fork (.fork (.fork (leaf 65425170161687) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835412069279418597398) (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)))) (.fork (.fork (leaf 767577832769376733023948816406) (.fork (leaf 35738356228151) (leaf 66528439902263))) (.fork (leaf 4210999) (.fork (leaf 4358455) (leaf 31339772813337))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136281) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524279119897) (leaf 66524816023577))) (.fork (leaf 70926620696633) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 68723570860077)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244535)))))) (.fork (.fork (.fork (.fork (leaf 35738356244527) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 34638576148527)))) (.fork (.fork (leaf 34638307647519) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432))) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 802244386511778662864833232900)) (.fork (leaf 4342085) (.fork (leaf 807196751205662003570263212038) (leaf 4342087)))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4292939)) (.fork (leaf 4342091) (.fork (leaf 4391243) (leaf 61029271330831))))) (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 53332689952847) (leaf 62129856716879)))) (.fork (.fork (leaf 62128917192783) (.fork (leaf 53331750412305) (leaf 62127843434513))) (.fork (leaf 62128917192721) (.fork (leaf 831958574674831012416107118608) (leaf 70926084087889)))))) (.fork (.fork (.fork (.fork (leaf 4342097) (leaf 4391249)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 836910939368709852820780105746) (leaf 4211027)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4342099) (leaf 117104230178837))) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540))))) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 4227413)) (.fork (leaf 4276565) (.fork (leaf 4342101) (leaf 4391253)))) (.fork (.fork (leaf 65427317907539) (.fork (leaf 65427317907479) (leaf 846815668756404478836625424406))) (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332690018391) (leaf 4211031)) (.fork (leaf 48934106603545) (.fork (leaf 66526963769431) (leaf 53332287348761)))) (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 52233044189211))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 53332555817045)))) (.fork (.fork (leaf 68725987057755) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (leaf 68725987057693) (.fork (leaf 68725718556701) (leaf 70926889394269)))))) (.fork (.fork (.fork (.fork (leaf 53332690034767) (leaf 69825498701915)) (.fork (leaf 53332690001999) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 866625127531762202371785605150))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4342111))))) (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690051153)) (.fork (leaf 53332555800657) (.fork (leaf 53332555800609) (leaf 871577492225609515379708264480)))) (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248))) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867)))) (.fork (.fork (leaf 4391265) (leaf 124802288099427)) (.fork (leaf 124801751244899) (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 61029942616163) (leaf 65427989127267)))))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 65428391780451)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 891386950115555052973120356392))) (.fork (leaf 70926621089897) (.fork (leaf 4227433) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4358505) (leaf 67627415068771)) (.fork (leaf 67627146567723) (.fork (leaf 62129722712109) (leaf 68726792478765)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 68726792429613))) (.fork (leaf 62129856929871) (.fork (leaf 62129856929839) (leaf 62129856897103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 69826438324271)))) (.fork (.fork (leaf 906244044492244896076461097006) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4292975) (.fork (leaf 62129856913489) (leaf 62129856913457))))) (.fork (.fork (.fork (leaf 62129454063665) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)))) (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 65428794531939) (leaf 67627817787491)))) (.fork (.fork (leaf 64329148555315) (.fork (leaf 67627952005219) (leaf 65428660183123))) (.fork (leaf 65428660183091) (.fork (leaf 67627683438675) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159701)) (.fork (leaf 66528306159669) (.fork (leaf 68727329415221) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329169461) (leaf 70926889590901)) (.fork (leaf 66528440377399) (.fork (leaf 69827109511223) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (leaf 926053502972486242928262037558)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4358519))))) (.fork (.fork (.fork (leaf 66528306077785) (leaf 66528306077753)) (.fork (leaf 66528305946681) (.fork (leaf 66527500640313) (leaf 931005867666333555936184696888)))) (.fork (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))))) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4391289) (.fork (leaf 69827377979507) (leaf 69827377979499))) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 68727732068443))))) (.fork (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611)))) (.fork (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 68727732084829))) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4391293)))) (.fork (.fork (leaf 4235779) (.fork (leaf 70927023841401) (leaf 70927023808609))) (.fork (leaf 70927023808577) (.fork (leaf 70927023611969) (leaf 70926889590897))))) (.fork (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241)))) (.fork (.fork (leaf 70926621089889) (.fork (leaf 70926621089857) (leaf 70926620958785))) (.fork (leaf 70926084087873) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4538757)))) (.fork (.fork (leaf 4571525) (.fork (leaf 91818415939715) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 109412615250051) (leaf 92918464454791))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)) (.fork (leaf 128106594902153) (.fork (leaf 4456841) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 131405532487823) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 88520417992845) (leaf 79724190703633))) (.fork (leaf 114909770817673) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392))))) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990414902064898750246649168008)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 99516339626117)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 1000319631452557349114944307220) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493))))) (.fork (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 1005271996146377638875499642902) (.fork (leaf 4407703) (leaf 87421711769627)))) (.fork (.fork (leaf 102814874558491) (.fork (leaf 120407060602907) (leaf 102815008776219))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 88521223397525) (.fork (leaf 103914654638235) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 4489629) (.fork (leaf 88521357615247) (leaf 105014166282395))) (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 4407711) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 1030033819615609697566438064160)) (.fork (leaf 1030033819615609698665949691936) (.fork (leaf 1030033819615609698666218192928) (leaf 1030033818471898054197563752480)))) (.fork (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4538785))) (.fork (leaf 4571553) (.fork (leaf 124805644050563) (leaf 124805778268291)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4571559) (leaf 101716168335497)) (.fork (leaf 128104447402121) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 4424105) (leaf 4456873)))))) (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4555179) (leaf 4571563))) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 95119232573485))))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653))) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 4555181) (.fork (leaf 96218744414351) (leaf 131403384938639)))) (.fork (.fork (leaf 96218475782191) (.fork (leaf 131404458745903) (leaf 131403384741935))) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))))) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 97318524526761)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321)))))) (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 133603213615283) (leaf 1074605100974805312646807699506)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4555187) (leaf 4571571))) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465668652625655670014004))))) (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4473269) (.fork (leaf 106115288703145) (leaf 136902151184553)))) (.fork (.fork (leaf 1089462195056333739223231430712) (.fork (leaf 4424121) (leaf 4473273))) (.fork (leaf 102816351084699) (.fork (leaf 138001260109979) (leaf 106115557187757))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 106115691405487) (.fork (leaf 140200686117051) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 141304358510783) (.fork (leaf 106115691389089) (leaf 106115557171361))))) (.fork (.fork (.fork (leaf 141300197728417) (leaf 141300197695649)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))) (.fork (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))))) (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 1119166712108040132263515553860)) (.fork (leaf 114912724066501) (.fork (leaf 119311307448517) (leaf 121510330736837)))) (.fork (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076506712518494186946630)) (.fork (leaf 114912858284231) (.fork (leaf 119311441666247) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4587975) (leaf 110514274869385))) (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 119310502125705))))) (.fork (.fork (.fork (leaf 114912455598217) (leaf 119310502109321)) (.fork (leaf 119311039013001) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))) (.fork (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 4424137) (leaf 4473289)))))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))) (.fork (.fork (leaf 114912858317003) (.fork (leaf 4489675) (leaf 4538827))) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (.fork (leaf 4587981) (leaf 122609439695047))) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 1143928535577245169356555534414)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230868558)) (.fork (leaf 132507191877839) (.fork (leaf 4407759) (leaf 114912858317001)))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132505178595473))))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 1148880900271092483463989821520)))) (.fork (.fork (leaf 4489681) (.fork (leaf 120410953392339) (leaf 133605092925651))) (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 119311441764563) (leaf 4522451)))))) (.fork (.fork (.fork (.fork (leaf 117112149942421) (leaf 121510599237781)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629363652716749034520660)))) (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 122609976631495))) (.fork (leaf 1163737994057486516208356474966) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270))))) (.fork (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 1163737994057491022557568614486)) (.fork (leaf 4407767) (.fork (leaf 119311441764553) (leaf 1168690358751333830316596068440)))) (.fork (.fork (leaf 4473305) (.fork (leaf 4587993) (leaf 138003542139035))) (.fork (leaf 138003407790235) (.fork (leaf 121510733455565) (leaf 1178595087991454503742496538716))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 122610245099727)) (.fork (leaf 140202699579599) (.fork (leaf 4563499) (leaf 127008962797667)))) (.fork (.fork (leaf 129207986053219) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4588003) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108608643239)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 132506789404841) (.fork (leaf 128108608430249) (leaf 132506789388457)))))) (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 138004481728715)))) (.fork (.fork (leaf 132507057873069) (.fork (leaf 130307900154029) (leaf 132507057823917))) (.fork (leaf 132507057627309) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 140203907735787) (leaf 140203907735783)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 140203773485231) (.fork (leaf 140203773452495) (leaf 140203773452463))) (.fork (leaf 140203773255855) (.fork (leaf 141304358904047) (leaf 1228113899115946189564484649072))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 134706483716307) (.fork (leaf 134706483716275) (leaf 138005018599603)))) (.fork (.fork (leaf 134706483601589) (.fork (leaf 134705544077493) (leaf 1238016210762704572061983604852))) (.fork (leaf 4424181) (.fork (leaf 4473333) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 140204713140347) (leaf 140204578857147)) (.fork (leaf 140204578857083) (.fork (leaf 140204578791611) (leaf 140204578791547)))) (.fork (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 141304224719085))) (.fork (leaf 141304224653533) (.fork (leaf 4465183) (leaf 140204310388927))))) (.fork (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)) (.fork (leaf 4432411) (.fork (leaf 141304358969537) (leaf 141304358904001)))) (.fork (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313))) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1351717)))) (.fork (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1450033))) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1548349))))) (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1663051) (.fork (leaf 1695823) (leaf 1712209))) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))) (.fork (.fork (leaf 1974385) (.fork (leaf 1990771) (leaf 2007157))) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701))))) (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 96216998600721) (.fork (leaf 99515533533201) (leaf 137998441078801)))) (.fork (.fork (leaf 138000454344751) (.fork (leaf 138000856997941) (leaf 138003004481621))) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 10200743947)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307)))) (.fork (.fork (leaf 14362001419) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))))) (.fork (.fork (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 105562780467216)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816))))) (.fork (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 10201751576) (.fork (leaf 11678146606) (leaf 12080799796)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 13422977096))) (.fork (leaf 13691412556) (.fork (leaf 13825630286) (leaf 14228283476))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 105563317338136))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))) (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 131951596797976)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 12885426211)))))) (.fork (.fork (.fork (.fork (leaf 12886237248) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 14227767331) (.fork (leaf 14362001443) (leaf 16107044899))))) (.fork (.fork (.fork (leaf 16107462768) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))) (.fork (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846))) (.fork (leaf 131953610063926) (.fork (leaf 12885450816) (leaf 109964048269376)))))) (.fork (.fork (.fork (.fork (leaf 112163071557696) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 131954281152576)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (.fork (leaf 112163608428616) (leaf 113263120072776))) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 131954818023496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113263388508236) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 131955086458956) (leaf 116562057658446)))) (.fork (.fork (leaf 117661569302606) (.fork (leaf 131955220676686) (leaf 117661971955796))) (.fork (leaf 131955623329876) (.fork (leaf 131955757547606) (leaf 2236427))))) (.fork (.fork (.fork (leaf 2236555) (leaf 2301963)) (.fork (leaf 2302091) (.fork (leaf 2531339) (leaf 2629643)))) (.fork (.fork (leaf 2629771) (.fork (leaf 2891787) (leaf 3022859))) (.fork (leaf 3088395) (.fork (leaf 3285003) (leaf 3285131)))))) (.fork (.fork (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3580043) (.fork (leaf 3678219) (leaf 3678347)))) (.fork (.fork (leaf 3743755) (.fork (leaf 3743883) (leaf 3776523))) (.fork (leaf 3776651) (.fork (leaf 4071435) (leaf 4071563))))) (.fork (.fork (.fork (leaf 18858770448) (leaf 20737818640)) (.fork (leaf 21543125008) (.fork (leaf 23690608656) (leaf 24764350480)))) (.fork (.fork (leaf 25301221392) (.fork (leaf 25569656848) (leaf 28522446864))) (.fork (leaf 28790882320) (.fork (leaf 29327753232) (leaf 30133059600)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30669930512) (leaf 30938365968)) (.fork (leaf 31072583696) (.fork (leaf 33354285072) (leaf 2236563)))) (.fork (.fork (leaf 2302099) (leaf 2531475)) (.fork (leaf 2629779) (.fork (leaf 2891923) (leaf 3022995))))) (.fork (.fork (.fork (leaf 3088531) (leaf 3121299)) (.fork (leaf 3481747) (.fork (leaf 3580051) (leaf 3678355)))) (.fork (.fork (leaf 3776659) (.fork (leaf 3793043) (leaf 3842195))) (.fork (leaf 3858579) (.fork (leaf 4071571) (leaf 18321965080)))))) (.fork (.fork (.fork (.fork (leaf 20335231000) (leaf 20737884184)) (.fork (leaf 21543190552) (.fork (leaf 22482714648) (leaf 23690674200)))) (.fork (.fork (leaf 24764416024) (.fork (leaf 25301286936) (leaf 25569722392))) (.fork (leaf 26106593304) (.fork (leaf 26911899672) (leaf 28522512408))))) (.fork (.fork (.fork (leaf 28925165592) (leaf 29327818776)) (.fork (leaf 30133125144) (.fork (leaf 30669996056) (leaf 30938431512)))) (.fork (.fork (leaf 31072649240) (.fork (leaf 31475302424) (leaf 33354350616))) (.fork (leaf 34293874712) (.fork (leaf 2236451) (leaf 2236579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2301987) (leaf 2531363)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2891811)))) (.fork (.fork (leaf 3022883) (.fork (leaf 3088419) (leaf 3088547))) (.fork (leaf 3121187) (.fork (leaf 3285027) (leaf 3285155))))) (.fork (.fork (.fork (leaf 3481635) (leaf 3481763)) (.fork (leaf 3580067) (.fork (leaf 3678243) (leaf 3678371)))) (.fork (.fork (leaf 3743779) (.fork (leaf 3743907) (leaf 3776547))) (.fork (leaf 3776675) (.fork (leaf 4071459) (leaf 4071587)))))) (.fork (.fork (.fork (.fork (leaf 18322145326) (leaf 21543370798)) (.fork (leaf 23690854446) (.fork (leaf 24764596270) (leaf 25301467182)))) (.fork (.fork (leaf 25569902638) (.fork (leaf 26912079918) (leaf 28522692654))) (.fork (leaf 30133305390) (.fork (leaf 30670176302) (leaf 30938611758))))) (.fork (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 18859065396) (.fork (leaf 20335460404) (leaf 21543419956)))) (.fork (.fork (leaf 23019814964) (.fork (leaf 23690903604) (leaf 24764645428))) (.fork (leaf 25301516340) (.fork (leaf 25569951796) (leaf 26912129076))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 28925394996) (leaf 30133354548)) (.fork (leaf 30670225460) (.fork (leaf 30938660916) (leaf 31475531828)))) (.fork (.fork (leaf 33354580020) (leaf 18322210870)) (.fork (leaf 18859081782) (.fork (leaf 20738129974) (leaf 21543436342))))) (.fork (.fork (.fork (leaf 23690919990) (leaf 24764661814)) (.fork (leaf 25301532726) (.fork (leaf 25569968182) (leaf 26912145462)))) (.fork (.fork (leaf 28522758198) (.fork (leaf 29328064566) (leaf 30133370934))) (.fork (leaf 30670241846) (.fork (leaf 30938677302) (leaf 31072895030)))))) (.fork (.fork (.fork (.fork (leaf 31475548214) (leaf 33354596406)) (.fork (leaf 34294120502) (.fork (leaf 18322292800) (leaf 18859163712)))) (.fork (.fork (leaf 20335558720) (.fork (leaf 20738211904) (leaf 21543518272))) (.fork (leaf 23691001920) (.fork (leaf 24764743744) (leaf 25301614656))))) (.fork (.fork (.fork (leaf 25570050112) (leaf 26106921024)) (.fork (leaf 26912227392) (.fork (leaf 28522840128) (leaf 30133452864)))) (.fork (.fork (leaf 30670323776) (.fork (leaf 30938759232) (leaf 31072976960))) (.fork (leaf 31475630144) (.fork (leaf 33354678336) (leaf 2236483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2236611) (leaf 2302019)) (.fork (leaf 2302147) (.fork (leaf 2531395) (leaf 2629699)))) (.fork (.fork (leaf 2629827) (.fork (leaf 2744387) (leaf 2793539))) (.fork (leaf 2809923) (.fork (leaf 2891843) (leaf 3022915))))) (.fork (.fork (.fork (leaf 3088451) (leaf 3088579)) (.fork (leaf 3121219) (.fork (leaf 3186755) (leaf 3285059)))) (.fork (.fork (leaf 3285187) (.fork (leaf 3481667) (leaf 3481795))) (.fork (leaf 3530819) (.fork (leaf 3579971) (leaf 3580099)))))) (.fork (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3743811) (.fork (leaf 3743939) (leaf 3776579)))) (.fork (.fork (leaf 3776707) (.fork (leaf 3792963) (leaf 3842115))) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4186179))))) (.fork (.fork (.fork (leaf 18322358344) (leaf 18859229256)) (.fork (leaf 20201406536) (.fork (leaf 20335624264) (leaf 20738277448)))) (.fork (.fork (leaf 21543583816) (.fork (leaf 23691067464) (leaf 24764809288))) (.fork (leaf 25301680200) (.fork (leaf 25570115656) (leaf 26912292936)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 28522905672) (leaf 28791341128)) (.fork (leaf 28925558856) (.fork (leaf 29328212040) (leaf 30133518408)))) (.fork (.fork (leaf 30938824776) (.fork (leaf 31609913416) (leaf 33354743880))) (.fork (leaf 18322391116) (.fork (leaf 18859262028) (leaf 20201439308))))) (.fork (.fork (.fork (leaf 20335657036) (leaf 20738310220)) (.fork (leaf 20872527948) (.fork (leaf 21543616588) (leaf 22483140684)))) (.fork (.fork (leaf 23691100236) (.fork (leaf 24764842060) (leaf 25301712972))) (.fork (leaf 25570148428) (.fork (leaf 26912325708) (leaf 28522938444)))))) (.fork (.fork (.fork (.fork (leaf 28925591628) (leaf 29328244812)) (.fork (leaf 30133551180) (.fork (leaf 30670422092) (leaf 31073075276)))) (.fork (.fork (leaf 31609946188) (.fork (leaf 33354776652) (leaf 34294300748))) (.fork (leaf 18322407502) (.fork (leaf 18859278414) (leaf 20738326606))))) (.fork (.fork (.fork (leaf 21543632974) (leaf 23691116622)) (.fork (leaf 24764858446) (.fork (leaf 25301729358) (leaf 25570164814)))) (.fork (.fork (leaf 26912342094) (.fork (leaf 28522954830) (leaf 29328261198))) (.fork (leaf 30133567566) (.fork (leaf 30670438478) (leaf 30938873934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 31475744846) (leaf 33354793038)) (.fork (leaf 18322456660) (.fork (leaf 18859327572) (leaf 21543682132)))) (.fork (.fork (leaf 23691165780) (.fork (leaf 24764907604) (leaf 25301778516))) (.fork (leaf 25570213972) (.fork (leaf 26912391252) (leaf 28523003988))))) (.fork (.fork (.fork (leaf 29328310356) (leaf 30133616724)) (.fork (leaf 30670487636) (.fork (leaf 30938923092) (leaf 31073140820)))) (.fork (.fork (leaf 33354842196) (.fork (leaf 18322473046) (leaf 18859343958))) (.fork (leaf 21543698518) (.fork (leaf 24764923990) (leaf 26912407638)))))) (.fork (.fork (.fork (.fork (leaf 28523020374) (leaf 30133633110)) (.fork (leaf 30938939478) (.fork (leaf 33354858582) (leaf 18322686064)))) (.fork (.fork (leaf 18859556976) (.fork (leaf 20738605168) (leaf 21543911536))) (.fork (leaf 22886088816) (.fork (leaf 23691395184) (leaf 25302007920))))) (.fork (.fork (.fork (leaf 25570443376) (leaf 26912620656)) (.fork (leaf 28523233392) (.fork (leaf 28925886576) (leaf 29328539760)))) (.fork (.fork (leaf 30133846128) (.fork (leaf 30670717040) (leaf 30939152496))) (.fork (leaf 31073370224) (.fork (leaf 31476023408) (leaf 33355071600))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,256322381096642822933975042,290172600616895098206425092,281815159004980933183323050757386932229,43893531317140859200334999466348552,290172304045878823540396041,29856974738307892275596510602104843,29856945013238511299420266272559116,186104251986542214890497141950568992800,186104251986539797038821883895200616482,43974660955555465882030788471492646,204715715923834479875035254791665913897,252573765106094788093570493781053444139,22717804197570936019325552790081583,2795589178279578608743152335584827031729545696354209435699,43567507215594198805125342282715189,252573765135816230549585931142220648502,2069084283749178021665724448001423702396984,42512821916204311943080085215842361,252573765106100831984798803976665862206,3763488851832612090560235606158,180786690887057399296261375476134842594,4536095224758256227553485590755,32886730854116157514563312765433374896712696565991,4496476306026850073976747790568,29856974738307891843248747082846444,329669314529127012267222960764056244462,22717804196366732980586534314742010,2308629783299049774904388932634775343337725,233962301564917945434038904101108486416,204715716399240931661029344854877540729,13738239170499473369203402596375472641592136058,43567269502090665129625028923593084,252573765581478272060221599536183153023,22717804196366732980586532435136897,180786691055417244786286724495748370819,3169205089899514502266808701316,34400878286054996355003299541553543,139864740232,140940972425,145237709194,110339658124,3644650234838908657026756776333,35421207669742643483023,281815159004971260743622292214492959121,3644650234838908665822849798546,24989711405599679413259709092336021,35569088025425112076695,42269670743487100654289191162679707,29856974738307892383682901658997148,2951377208353343733151826252189,149531234718,129667010975,139865002400,149533528481,212692057414605377573633345066795798947,3347527697054309484932488565156,129667797414,3644632100508856551023087980969,1484759985806680735895459857299617038740705919328588204,3723878398533872701730916635055,30506011848043778176203174583112113,28337441763843861025203,10397551317006367000822953176407099044461141174114772586935,212692057929625910616795628322530791865,329668097554835392535778668967513035194,2206991148294064896001969964121238533673771585601999573436,212692057483959033993285395959386706365,3169281252668872079474821173694,25962752021863400093065534578921921,25962752094399687139706233443357122,249914984595977343288003923809345999300,212692057335377215059369014069516308934,3624840776063483376198047175111,265862232723678548598829126245079847396,25962722379003041012121119165551079,212692057483930019773614647058216292840,186104252075671479867369263687937561065,43162096766047774152942870219264490,186104251986539797038821883895201075691,43242750948432238402841872903016941,285803329997958015855437189731939979759,30830530399284353119650688324735472,3208861485626584720714412200433,281816538773338266188432059822844940786,1646051901543018563886270415056885713136234983052650807134857068980770429058333589899951346163,201928716485395081792064880099754713595891631449892346610822729592043504076529866547859956,1768274060123221132405128649352984771898597950181051403996539116562809614128376352939168764405,1670496333259032402349687685043136174830820996660410307154733730004823449632835627537405317622,1646051901543018563886270320690487748580860047473481934011330029128011913384675788507929252343,1572718606394977048497343726910161358546870608678437549363223449651417663293461030977313968632,15553694618489882557889276305019279619200876646991554047697039085023595841686487070823400542048761,29856945013239396743135804331037178,329669314529127012267078777397937967611,29856945013238511299349896722158076,212690516010896621932307325074059301375]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1102180852761899301913474391339951567162323677774818547191242838486874548116430168812120881826897861902377268689287607903017458209803327492214099713791331639459045287003216981504198257544893840042051022969715649151270214375700065095904887583501663827792457826922919794493476263606098965927151082170245918932089383090141877127426540925898596766901455808215131865886215811063133704151077399478701692256019181358522049637429907805498160465533209665004043793657613508568171494032077149663828376218647673657581279620420353523509674792917943810390789811707407323812296967485031440515536550881716831558918414989419166267505295286763502861301530396211805310060900566821994201194233920584443183870006431858713353960418997005480147179208905001497269357140034913275871191793395623083501971032402881453175994615143496709949763962768311507837494377307847972795016729221686233728623752764018130159319113236954813693733510777776923173433051216670775136933802969861397928774642667221760566327368488638168049033341383447140369664141415069256933073869825529158984212829384173714311620860212855304048099895033036950870386017670383149693761329431584630130821184123976406222396835674201363989842690992219803613908115648122935817317510181563037982672366635335510345140939947850643059035501010881511873166173835849257821278344407524467870708412453089778957712160854306222770802173329378096260550576115456214492488104776936356343985698192879889382967998196954210747575585530987505769036950274317028212979957811571779678107038246907580380659447143670540242089130861794145438588623217982038415010491923715717909712913848990171805094660804361168715924518356232533096777917820994289647889105558923613128284188926628942384269389188201435763457179150656168025542907983167533770048981363365104600719524062753032534625409584504492255477211208998035644925419856642765820667708248165178323945362849155763452175077356732785280138717094193963440734309256630161116416609649435882138266205769163436550878498804819043908489278634792808124838307187726482743910467338223319858407608727469136726846794380651579335436920886449711911375735850974809252088226627901830888365130434151201684767074002757370954218926068372556950673947316046605801392478164482377219209543149054368008626692239738771056330687931628626118816739269499650694442475080316981072597468316536508796569833221847637248658598048556349977996819742288673076309061091922821286847161560898267418999840857448110572616055909520321653289751308883625099728688106604601241149065120879952234721754323678446322531937089307046032896512071587307895005336125204016861245616348544565128812032447009115218652238221563804578105988274172917854694829334565698640965522783975387414311126518804020988286747168483276602667094525366460361172957665342100693772103104873355624578958706797683699936399866330456880355427882936335823550802011654421978871716509677904565485954771350882319865495835622164436035725145814201654021450014914484756129966972906083067412464916630614564064273351323341944836726951315863735575988925256540818182313410559486160575645105303678753909221802784288635158804451484173116660954154165901151499676052305817468110809391954973749432915327057651015696846887314202463849644220059330310598142465584917085117927779729422)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [25962722349988821341376621411570178,314022468306305668797338186330953905777848085025913091889644725450335348109977341286412061150184037077532169766965764,32454242362093741088905258800255496,4679299418722177576979073678418285380113703453914468830878061399972125781031949432128910749820188977083453965,4912455596463784758257670165007,25962682735907564155164629111149073,37321971159045143031472553543995923,571203541723673010592143068455963094948803847204905102667760352163025058043742911980258176080906334507544,25962603507745050016945417319125530,2341300881777161219535163002771723456516635,149533594140,34887794776707811614253449079099936,904032306555553959086944797447808493758212629883982373,220046932590660067380695590,42594189297145527381072347183256104,35374632025900666463176820036080170,200934070012575508286898232506163055246687017513852775147867435196290516770590306214351407,258732558818279822996542000,4912455596463820795857493037617,10348640242513888695765120031128780664122118715,2269384910301371290001152152346168689626472799312187747080783483330616067812522184492035871292,44542568424457712653901311507501631,200727545010123037155373195676716569152,40242836246231324181125711494943301,41945152189828673927506035142103649,38133366589275718217158620500136547,2733473160643470340087429075556,204715715923870748239973569215937516134,30830530399281991810323858977591913,8965819794361908428420703800144429048618816109,30830976061325863755319075577107056,30830976061325863755319076650914419,2693952182760441666778899550838,3268289863133308068728265839223,40242687689799242288995239051301498,4912454387537965143628763894397,30506011848044368562085525836173950,200727545010068633427437175704557556353,2236792334680019512620857021331618639049649305013532767070605236140945967016308797193101513347,30830530399284353119650679734309509,305741587804222453912633502745214980743,69726994839306601232513687334651677026049920953679326461409274245503613312335712331521234845285225098,2911758290802529200292499755659,3704068939758483449699226030733,24502874109260193320881697697501839,24502874146735860711267074377716368,5556157812406466560071081202322,571203541923946239641201509616453695678109729365309032034745692940378346606757993270965360743840943903382,22392612138036380899976930207601303,200734117808355358642840545602935657113,1481023850745307100354381416260042962178714,252567355894381476621533790031094125214,63734730825566726252309732350425322170970206911245606839237308468054746624654632009750812190986426639366277567137,265862475865002157194043504385235358371,25962752089563983933327306921513637,1644360053834124834132871930343372253205162,34401264537855543892709526683783853,42837340469862738669863241236419253,5189572799381311270169442849464,43486615319706200879726026239840954,2232718262727350562159778695044124547281026273312208712330308494026632688367516558444022993599,2249014550538026450849926260551399572569438020461536202335397617621467738765623252093490172608,45110396607160740651623352146137795,45110475893359959425771834543510212,45434994447018386152554990564086469,138791064262,138791326407,138792374984,138790015689,138790802123,138792243916,138792637133,138793161422,138793423567,41944676733798531495709248820712144,41944914447302065171209562179834577,5120248157181329974775091892946,139867362003,42269195287456958222492404841288405,42269433000960491897992718200410838,42269928198736575439057253054943959,145238495960,145237447385,145239020250,145240330971,145236660956,145236923101,145238758111,2204199759058667735240561890317068588472825810714877787060426988951275866220095409894167155424,2204199759058667756952020455406393253026305715800885604821402527735671350170829844557455430369,146312434404,146312958693,2220496046869343623930709455824343613761237557864205277065516112546110916618202103543634334438,44218049870799285927118155486925543,44217970584600067152969673089553128,140937827049,140939793130,140940448491,42593713841115384949275560861864684,42594684465900306836864789362381549,142011306734,142014452463,42918232394773811676058716882440944,143087670001,143085310706,143087145715,143085048564,143085179637,143086752502,143086818039,143086949112,143087211257,143087276794,143087604475,43242988661935772078342186262139644,144159052541,144159970046,144158790399,144158921472,144160363265,147385389826,147384996611,147386045188,147386569477,147387486982,147384341256,147385520905,148457952010,148461097739,2253088622490695401311004586838893664338061052162860257075694359735781017414415490842568692492,149531693837,149532218126,2269384910301371311712610717435493354179952704398195564841759022115011551763256619155324146448,150606156561,150607008530,150605435667,150606222100,150605959957,150606549783,2285681198112047178691299717853443714914884546461515237085872606925451118210628878141503050520,42269848960903835281478738002481945,42188739131948003989034980151104282,42188976845453308407842385458303771,41945587930209488362755018442871580,43162037289307330768059620097659677,42269611266746657269405941041074974,132931562292566370073920231939003257631,135590018323750283076860014856335921952,43811946032154885476094455557788449,15903033485536136137873670581392162,44217594224227918884573400583508771,44542112777886345611356556604085028,45191149885203199064922868645237541,45515668438861625791706024665813798,130279922101853633253984182421229277991,44461220852975272587126889360790313,43893333193531506056603218662593322,45110416416619516040888584421905195,44217990394058842542234905365320492,156864157617870763629943417648714355501,156865131292377609901809105535169205038,25963197756440607443559670334100271,40242836246231619887554211526120240,200934070012575508286898244025498744279325559454669287980329232053316702765909862048338737,24649501524096079320320419934052089061998490167223186842141446483403748056217024729906,1768274060123221135123202056556262818196180311292530076600316888843410481543962423013282157363,26286993318058866233089087030530868,37159692081219635016118158491751221,15553694618489882580126785634519222425361268474601006944041760049197800680749958934573975025750838,30830976061325863755319075576124215,3644646608061341711345616720696,32291636424574613711617968346075961,3169281252668908119266956415802,3169281252668872081673844429627,2614616411533125862831633339196,4437086614293784211702045217597,4437010451524426632295009489726,30830500683885788332523516058833727,30830500677841897104213320446415680,3723878398533908730527935632193,3723878398533872701730916668226,3723878398533908756916214698819,4952064843050818288247934423876,3723869935610413541557664486213,3763492480381300689683561190214,3723878398533908756920510714695,2614616411532981747643557483336,3644650234838872628229737812809,3327718237245794467389037351754,2674044787859293618926168249163,4912455596463784758257938600780,3941811461496542637806823084877,3307908780684068547398021354318,3307889435804919377075756274511,3307908778618033211142551573328,4674761435005335321266384278353,3466384448673483194015612343122,216680227991626147811965585191812043603,2733473164185317259833700914004,4357848780225334956892925727573,3723878398533908756920509666134,3347527697054273456135469601623,4714380351965818014969986159448,5051104882929962842485103203161,4575714142308998702820923478874,3565402728330794740662689600347,4575714142308998702819847902044,4575714142308980677426222142301,4912455596463820795851050586974,4912437462133768681051288769375,4120135278462438790265752261472,4120135278462438794664872776545,280485769175771770241790212776003834722,4120135273887592216790255014755,4595523601084369933855959290724,4120135278462438794663798772581,4437086614293820240499064181606,4437086614293820249297305211751,4437086614293820249295157203816,3169281252668908119269104423785,3644650234838908665829293298538,3644650234838908665829292249963,4496476307207549781085215986540,4476666848432160529054062220141,25962603507745050016945417319617390,40242687689799242252902669551702895,281816538773338265745710202053815702384,3169272794910591342927906902897,36348603640773775629365205426770802,1094463083951787896189621329853276509967219,4437085405367964597072870511476,265862394982951749853871815225852302197,25962722379003041012127721604518774,40242836246231324739633639013782391,1312262408297816423598194070803927000159096,40242836263157024156124960578114425,252563461602398424272678468130918798202,30507200268063640538086415674381179,244597423605431251003163463579737822076,571203541723624121728468147892814746612525032321401760856578130726986871136868031267162984812302465176445,181245115454917082018488752111769658049384592708478,1269232338501753784280145374108639786889889920920589183,571203542057445441323473280199307460589557675317989001799440824707429024850496816720262419219766981170049,30506011848043777960030392737829762,5110351897358949323736796631947,303082807254490927556011996220332708748,2308633109533045621389528261846635585475479,2896563935180329289225474785376220488995749,265862476172014914599450145013847561156,247859458934640286225929161,10348678368097500151653711845549309515910616013,30506011845625926320801142173078485,38332820820253027081074075946365800648180626476763504434904360847361424727820644837059819554787889571378576495579,69726994863764960002835557638081738348970711183582106260602853728893336702295198649286017430974632926,353584789282056866021444330250694628320,69726994863764960002835557638081738348970711183582106260602853728893336702295198649286017430974632930,51629137798444287204793152849381328764831024900942972408566756,220046932590541312071832549,303081509170366728758077727072353260518,5787304842078907444896863923621664292148610783180218962928,10544766670267242386942714080437423178983288814222006817779,10544766670267242479508822560052658957732427532658234889204,150108592584283913414867134048974267885887655767776078371052898134035570317947391036799821874692625397,36347989618887069809970807240135671,22068687928581750510445708561355768,9278237151391297866082677175252376189745763325,51629137798444287204793152849381477343023771780394321244328958,1159812585496234119391464426114714198742015]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 76261856662682576032079851501122516373831415066363769108793610747259671803178863063897802264843121248737281357671168911522036051964650800886325591056662733891738070680265571775191375876942197487653519161606106402203482193679574616084984387161891097575936395017061058936814351266111555525032516580190631650704521940851441391057384816622739635107141074645759369818734134347037375212298402367298295219695582693149971384474491965622975781718329059321203700936184071957531243658144133048517659459107650579026462550641197379916850494796609361074258918198601921671821214871849817639343147410880030149143313917154044644452872789491408447967641329446008502686670977503850324782894994178603064128709538752100095085062597985677239444691439263356474087562120775735087761595484411189627761528082243817728029634110837788196824683847721955176285789453884188752169300358032399563882154851666951283428366707759341180378594624834778926923908181981021735210667593023607338867504459892676967283952447135802787251767516907352461480165281599974346576149009552578604549935605137866352756642369189208049769058395232048310937553149607089201601591643972771843561187670271125075694578602938760852118476161359197034726749387470071408576602125808134734233371747254944812252341847073196558640544201038287926676166970550829836779802268345495392336574719892497425455510926870719201853298702264542821331638666411673376013038472419190396696700874901245893180977136709833612377268123218397329817162408192462825349137957276666087410797778537689371933855208003783784872126569971561082918742562736467786648832532123565534185532391310770388790395818142714675208162604553349054198333444540483302822885448586360288748050600686568872181970314086473689364181047833725262944324857087820975907929989618225360618817331427253192742527989632677373135034668048475096745255432041147827171932270507826948297612936882335823172837135225496189307258340207893905678877927510612433795671574047133948901051603332339558940372254743118897605801188225416327934817885630280016134548578282841703285177680495854536202576083939207471758447342596126593972080823331278501758815056569652093114387820411057643078681385665025690925145952919233057499191258029638440205323863828008064760581699713534702790995572608977378332770152654467106264551732468366468348949041592818683208291388493954751407757597914470937550915284796612395593484806877349470259023241145728037773648936486210238880013957272028369294110678764844668305908867084142854138158967178756647896244805112340980397746419245324244901966078799308095645077952420830313279405721812702076009838280176783737722108755843213328358395032456223211044556734328152907871764635192620434402804840797577350882027180158025340822729771415687930011512740988669794038593253531410400448935612507285738157059567499249905609917863479982342352584035012552546270991534567068611514007657139175236529947672723316003492335273600568480935258339940700974294360646233307017912652338185868130594027160059783516725350680163092797713749366871258425425463031881338399412455531049131177887557453700191610206395291189551365239044390398329809603137442909855934786313880085339692527613422179329288761559444817543433096987959275779191135426322420925656242319905078339316324418994160111027808870138983248751899685500570957107752152510458579954168189755891610370872485994594870189300759524525010241281195376012637931752597853839452482510516754559545228670552928559253389290445985690036938768335425923264166657199988410480590239569570435920632868603564134567487987263872874391405670491867583402466019810815288782696106822880256635067160746951414923556825896452946805648442058274711605608723522914596874866555150449689758413447381940887147848583869764573052512818029176596161998543921618651024723420589219725975927737097638462440663777488495894453661037246013409905047761538061219334165030158420513709728696513088333467451999353343281925378250484273968808602753249357169982297317396083239969586012694210680679079671116073797128921680068585400566760478188396738331720673304491051309820329722950498943929140640405115899292632921684839122)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [141578684752969146859654903991028683777,30830976061325863755319075576910851,1263261749083912920786357703147558789714949,252563705030931376126233574522846286855,2204199759058667741574267027107725240596152638448207281254400243034062092900565182304633492489,18056804426208606087090683226387240388344285083885337525247525960157123025852361020207036869383178,9927211731502707763148021801948522424326815897292228071407031271991477034950004476046740491387232747879928845,1481023850745307100354381416260042961982480,29856974723800339718400574065513491,233962301564917944548451073376853660694,8377986838148160479557678694762199061549439933697357086541837378596350678609158624050753558385726,91716007855146849869109688772221386923309938775108,51023910362474708535125425297247599676760350224656827163432912362144797829,37484418632984506334753980345160839,68632468186263345109526837958944645929542088319586127425592065023017457901548373056484172795925271814,8965819794361908428420703800144466432014161184,422941277829831437696363803423113774019699016846778463016052069674,303082807244587407241764982834264806722,305740289611161948329642283204863235396,1047163324500679627383582467880336286201496007025042001489997449498146242047482166753475270043,38332820820253027081074075945455174601330981902279229612032446210069910104378549762441100682935080886278607345059,11182087256052562950760103708399113960963103997317276439975,303081428020921273522829946884962129382,33270094733347751641151575126416588290736524295463656001583098751339235620934479255016,8511596049719679756412072041927955424069820679398901035730316840770229319226545060658000354874857,1219572964319937301725346189506584581307651580583391415761463529942748478096432707305162568396015598116775189754394884034321659997329897375766015]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 99659207396530239877025060461516867302728696471631545575653128125765278470091277172518609343517983934312420882813747752118761252688882708762841043310604143914561599306368483431567115896101450559139646257369559543429592601004226830185660099163851130512138331810205617063939444982604614270845851782450416600738877710145566168215225663890706688818566540058547677007931884292006205457770322181818596854486875559503049238953126075428601640976080657916344445781000429211675689177525658386210967098114001887044986531535875049926495206037530940862382447868197232376325866275957174299896485040853011464283937708272933481647568852993618852560762898041772518990859907421756902868997760612291865775885259440641802355432321142428518424366335179243854208032314538110957760958825734811808993753396812915587998438695397404291302208680370964947311644726205627107904117525654419284183211938343384729766976808532257257476749081701039802429628836930835883078857751169223203918047068888186274658647947707567091032598688663172732741427535251009544131561475905146308736942274541957132272811492974757747733992310013319150563283414076477285558927844885551833008600839523768517290794311208602438508968750222854472374634750952456348544145546048032512328630775246752055674622758994169911128024972694228533001796571754120351286805421230435153895843928322453619876904114675514643936227379098943459843599009593846422359831527433006015251265165634996873614588362344690119759964839107708212795809090097077539017732995898558075459661319165210370677617473602991108353171503801927436265081447295765920222075936079694642066534796872789999526602188981060834871702693113843984083890698935458848973568611227112876708636017102864151674369243939196201360123615435294982931789419345348449862354018660947099948126560108286500590169334123521653938927611863085784580184697705908555311887781346029684051704880982220991222387258634496897728371389586996556645567569695776666170074372835065872254763023193241843045010925564371076334334650681098387485093396212041431701725283706402692380186799258864785461855010718691598567604715735932063085822075356022612579134619566446311916227583533120730417007608882662971492823101821885147100395817172080101796903271972545150896355668352905479826289040201156213634361837490864684058178546328472293914271157614985573853703140944656788269878962672763165281564391079336279292846798789445903403134803177094166401248975566416219273642869987511833390454088346116125307648364893187623030378184406586225400237115773326082561449558033525763159632406451612761255665852639756671055943307816780711380466796929084169144340655104483035528244242926097786887925541725227441557147173588946503747534938260996401282668411872814871179077131561863238774771253088122442221553683002101197161928212065452116257800760)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2814898823222011153470953464510555282019853,30830530399283615249872336041448975,305740289611161949215212099532488087057,372203474579307724337596985681841821278,8578361954309749943992231682097520761894925672540726379518373534382444760831892674614053816080140,244591987919657472651178308204752181005,40242836263157024156074383848740622,212690516020836410021178806148493481743,36348613544294975356125141701793553,30506011845625926573037897893189394,25962752094399687247816819930994451,297767842768886324380384625457659942676,25962752094407951443202838046873365,329669314667782341296265610299314706198,18323802805698719899275773199337679185289020479464853316778917564151593422419963481856608075781911,1677031144686099795064038543006562897467161,37240900967143111301280301044537114,25962752094399687139712835882325787,69726994851540753151825389608662069008997921481900058896192129232273988126618876999709630855963219742,28559851380101300345954324523783967,69726994863762968706201356154352257773206754072913700199553917595261028638520262850459638762675902240,571203541857196653721827080246127947507517166672625698957945956657692699148325026642049445023446925055778,3211666673355196804509224523548354820213675813,101027169409789287469257161853563410216,2285681198112047178691299717853443714914884549019321535599130312442108938280273943972889761578,5620408538847735341439116704470729969573631788,61873882743110768079272927116355900239228074247995471080003374,28559851265248772599960081387231025,204715715834672574343773432228915320626,265862475865002153651944363268621473587,204715715923870747649659740058528388916,174443973988401363246565036099699655027577094983116954663274223413,36997412994932088985341109347817271,233962301564917945138945061923259389752,32453885830526723783090145503745850,34238985495089327422093531833014075,2253088622490695401311004586838893664338061054720666555588952065252438837484060556673955403581,281815159004971260741442338887001478975,233962301564951795799709984695933474624,4660468099328200743427898453007727726108003493115225703971800611174147540130942078803643486556854578034878755408927004481,571203541923946249589123424767697190579485647133864446526221012959231980195767782185192890767437160781635,6154876281482826839552003768441090460240063201800580568903,265862476172013705378482625205320030024,27748455804794756830026510030837579,751327671079381300143742187551609514912241527158019916,949721497678260896389331405616183909300802469456322214650937094569118545933431092919465315959543455553359,36348613619248819002193903611189073,29856974723799896564089489206974291,281815159173344405303593612030386640724,36348613619248819020208301852235607,36348613619248819020188510105638744,3666789717468756055520180534594975302442822852179804280407148453795678,7405832655303098032860191660972618321080153553078332102495,7405832655303098032860191661111268814701209764465127921504,4575714142308980684023291909986,41378651200962255605622576806565731,41378651200962255191273814338541412,305741587804222453913786439643521488741,2482843722555726864727908406820889285629798,18323802805698719899275773199337679185289020479462295644284875497629815613814203472680945724954471,82526759442496078066694991979836021566794413825187039765195534558227794184495609811715205464588075616172806248296,3724019843887875353464639559529,29856974723799453842299890167158635,30506011845625926320820933382346606,3724022261739514582722989004683,212690516020829156466243086382749718462,15482503036180192413767363063604877786150269331277579149188086472858530001701527361471,314022468269594011086962451039064461975227725088593645323977572106352226508916890006910926414862784273097143995176959]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 71794164565513113829729152220019024473483581747136184465999826344206978842580698078589774118514646344589167507595325293048835677143762407479860656149774079579428020217045715180552317214265089981327844375507358552350994682887212603068727618792693975248814236680600780797377461624689344994783491699689569396889241762979074223065203874044935511049324533301196576212572487566117569961143011133050174479900092440629732573337720479166074641273922590215430894643942808299570550941866947272556581409617657489928920972970579770544536825619831129781932317187292509502076688281815352100920414516442832483969136902154505309027739796252824471462478583867182748870970159240979544534895548556219067589749797080288803945942337244686278861450164612839019697817592199045311834629138477029581573496668158996187854911875290065860253050366561081273272031134994011729228948162908140376290852492603004104408617569648678731620071284735173440848592729028471757807522968377045097231489504163204375304166508479516344482949101710087490133780997026329875160958099884769237065208625209569398824902689396131717145916620473988046866928010929181898816854730216806148648659113629215037337306092251664744387631520925218299256068093946809890818450361248153363734885643017228714957960115001027024471502088728459123103958578440362642818285263712951039727089438875361603909973091169610018915079457978596086642911546826664198233542168024655398071529960905504320945529501054143271210912936445924710492160325452835773480884629512362444160788247515061201428453078911632998109169779289414637472247312250086605869122980307948423835032816672005404298133018385429995431625058019568374622837153246632665463731293258049542932118985415197188234192929432133466751246186865594347857895678366494656392501484779244407662096236169926339391137910039502026742684139161831216074674779775630705438138464868490502287246796576919638959299027461299566769639692215560344265447897157048246945207794969366312389215652530779151840549424254674614173590318127226419564420171259158193858691555918595102578398567943237269581787337470181283214343270342595446870874290912357838485191463041666646840540305592285164695197273163338960495303636994266872460238149939471756294557656286822067329977676093208438490248097283924319684587339790638865019953455079541602895587068070828670882785836129094792448266218674640391155129425775693552347618375004442872599795180463068449376476120536645053811054332379190402943621276840060673437296420328442977828295401877265034060004989868801563154697741861037807933471156277499263807189061824388614249773326467680842911531452735455140952107381732305417020529741120245017872118171191926360686735190736577032210231045560465865573971391273593534610446994465118741051072882914733680569851207323936232537755604591430770505676009448498400143884344950696346265559736265185219946693580222563030021854320996655782064254688766579661379470842593891546232704853955801627731825051178261234552509542422098109974889951279270505400829247368877809771345554914271272206293416464069718870453129013)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1101591524076281256508200652894183043474139179897100319,150108592584283913779169441578232800200172056220567898224970299170934790544795295923181208747302459427,233962301564917944548577176378059790372,45191318289781158529746954191280166,38332820838172078710608496009012475089084083905999020174727977463904457778197076785802962061098831341543270651944,36997412993724048717548217946085418,303082807244587407094082820692123064363,30506011840789484884347094132561964,10544766676478624438165159962418319496776630366195948198144,25962752021863252519134941309999362,212690516020836418285482280756957944067,134470283546630348015702813886870229444198434117895,1677031148742631301095789977472634523883785,29856974723799896564157659196332299,5716005690453829319751669583890992020991286702870328944601574228400403,40242836263157024156074383580240148,116932263533857540553692416912386727294233739729179,1039013189845394374722643260413051693440324952292600199784577971343674494007965928096685725988,5716005690454001102929915392217054021620731186371920858858255186172198,88431287059663199562113333663126607758584455469351,14117795160804815050362431677700392,2703812178204452702422282311978,233962301535226727747097546739365714219,245260739499398512666779906751748643117,446096283949101959950211376,353583896776798888393265819896591227186,11683460271360928952060639893887285,4575694797429831498292830640438,52093929536524157819194,2204272368494217291487505707371905995729964964759193908352345619752546198177059201160303614267,571203542057457666523999228649352337436784734999288127354032304022433800256237381755550561317033570736444,28559851247114885305742838762871103,2814898825899734948486219871193763530479936,236968727547448260767086522290024252662352056466834517009813838149,289791500574969112473386972039515609414,29938074632308680851132003371260234,2249014550538159851482555239020876064204326852197691031750446034891044468288109885672563939659,180791640716103037802978328794078910797,269408099157023010857464874322448136472502234062625105,3644641772358171363418626857299,285803329829580036330057194135986018645,36347989618887069809970807240137048,29856945013239396436858044321012057,10073995642926072339891114764280784909941888147633156852647643195731406136929611884445990645046546623871850843,204715715923878005484186006542571313500,200727545634048443732645679314963470686,41378651200962255659665772335012191,571203542324468270219810450514677886418592629805298443443135314940389889411144087644908857698123234154849,303083537579696611560004540344373090658,40242687689799242252957645939317092,42090562382721712192303946048115227054482150836239208696762788763912208961828067006332548804355491233668318468455,30506011845625926572996116450417001,29856945013238510993142506262534506,35374939035030409237454178627524971,30506011845625926320801133582129517,29856974738307892383735677410908527,329669314667782341296247521126498343281,22068687852419423748623281525496179,281816538773349146078086733716388059508,5138008103359584007849602789076565802549090678251856530366551362693049089741286829252567018333490962214525302,2955855452973851280429864130563700547566652550972967491189056972268637910266881374659807574777396724187989577514137049722157868882299,354244615769565360657607717522465986941,2955855452973851280429864130563700547566652550972967491189056972268637910266881374659807574777396724187989577514137049737551568542079,308711156829611785179660203897465012917408184018218733014898460381901144620963041803079030293762479404536661676873534139715033477,42090562382721712192303946048115227054482150836239208696762788764277584371160792735883470012534598017379320568198,36348613544293647100473243922864520,3704068939758213198527815981451,3723869935610413561348873787793,2085256124882492848205899543837380560241562512016207988311387152599679820380715507516288812717036047740788521200420925110249272220055,212690515951494842859704873955001112984,37484418605178179447921781963692443,1287202962679106736687261877917840783126101621098420636,42090562382721712192303946048115227054482150836239208696762788763912208961828067817678460224138276183325680966046,353584464694173729691511836379152718240,10055269136042197188072511036073055427328669478417432874386227421097445690027554145066435976454579319800207780,3763488853013491957046961412517,11240925983341441521007394059237973753093757351,353584464743682867896637870471059151272,20717255038961088373630652898392412158524037261453675253160264393935261785641006008247771986981213755391456739868862294569628032050665903,3723878398533908730527935535537,3644650234838872628229469378995,353584951580955029456525739244800514485,22068856289649154070303106226592185,40242836263157024156127160138373563,252563705030939839788697532302248221116,25962752089563983933305310782462397,2297479706150307651074146108265531542241286735132792419164521057204613158606576068,186104252313394660267135303733100157382,206045106198746787804854419809362549192,40242836246231619959664587495086537,269408099157033899893044085076450046244453651451058635,42090562382721712192303946048115227054482150836239208696762788764277584371160128121885577554598110085052161432014,7780118508980313263227370753711392268982210009130394978687379996614730958477608023067291212088285063458068952,32453885800303577860326058170489308,42090562382721712192303946048115227054482150836239208696762788764277584371153481576179226694318950397117934442973,571203541723575226896671608671935730950900628493409735929704543936602371674502384447103746620621214456288,289786957275600183955413381805773593058,329669233399483758267625721757064141285,281815159173344405303521543444453661158,2824649826625587333360467362006302228728363250896663327898671231442665397272413450571526910669709616952590384513199217131,42090562382721712192303946048115227054482150836239208696762788764277584371160792735883463967167594152490461927918,40242836263157023633650230003931631,4437086614293820233901189405168,344805887039256266279353926026159940030317779650471597643880765556965990476544961243056223041765193317092954881497587,180789044280397931634582743388680100341,249905248999747460172139049569671027190,200727545099191854217987136265122159096,29856964829951874786153388748282361,22717804256813466701143979221195258,43484089617517742749910672974078077134029203806718,22124680539817591831485038769703506774580435455]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 81771352891236479875040624586693584056662268652363039689541682133681087682650403464595577037526723387765182271221404327000341842870652822790104198305007964327623916703239533324331252034857148335505961195451434260075295053206558788509393587072044673329753138990676774675862889293044717488392561790502044960663788345937771240429412275205004952155174718405399575073960597723460837068803232361118293581663174548853322977174307403656520251383832679628494118660908736358712625824867913660420616263035898763911673839318172961622967386496327497091827407530699599954482015851669552849136453071332268363129182623783142913851351116400290071015064488003583095918884960176745569355525502025031506353932804922980800914752213038201522129919277211080693895145150049649620014013665905906070333556755347355722047953637069433058477596506523622694829761896052549280961444663197778094511417442106337853741247082392142023732768045025220719861670349801907622980094434464700236550527342574783199759977745387517473622111740114173109356145222589105600167505174066852089780489162432981524361326323250290319197941232344197786375437153661327902629120057044267125220979452200792592387175142003869124269292250717386410245598964367023900292161700108586014941514426134984868697922645568439783527229149869594837004394010035087667330721259223997877585087327479792959995227009612985495422962893194005414241179250479694349604559578437596838772039953059546519867520673101708580052122840527143706202163841915225892988235941947228656422122852179929533298291265008809989258698553872071069987772500584314953153193647636428757962441659487987796214593472788216910805910322555400537388772677256106966777712724766064753761032983346984817356571434371230965985105468975085417594976954134531944937109824241398050886364164716547987340479203838833867739225507575999449573395141745704014855270606254237727838138129703598413148167969624970736829580234827074292421338008833517725039005517838873216938522400893333561699468739328564930240183879133095937492385832326512354694691605346982965778652135086434415180590616514965572155401683634469701983878246331220352085375378673940978279883720201555579906589669091252276630987843559259862036969701145732949310899296657650382254027141568120225032251133534197093434063392354817959297196412843386728837289631179128704877061101784860130728550560626206111927885693312554722389940535278112375810890167684765447627235754279232373812135921332414451536817232304338792601243028757990943439598947790576341932788651469699680597007142456420595210718721280419370989527469232369101360262794857711064754234368512263100591807663853873891171578245844978020536516373587113632673354203932428435326132584293016934096884291788733572140793399933829442685508467622714350746863436992981538405822882004712032867349117031631132601889730073872450725208888535750899835652555631033207812751436393518459320336232040597124469048402518359249175928858033345758735823268891332729012541464784616583635865717858310055718128951714936252014416592065225127634096724633530175255058717000095001454358827031800189532076681178789136331281234754891448400952349608572088185572575809551221896143281915514753230242843419124166604885983930562002697683869045)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [25962752079892577412450068075026944,37321971167507476194809173950994946,348267877318712142683245419468543040004,305741993452420571576293064305409399304,29856974723800044570455812831877642,212690515951494842859830994535776786955,69726994863764960002835557638081738348970711183582106260602853728893336702295198649286017430974634508,281811994919364948582176132473665362448,265862476172014913714006429475520649746,212686865157322237048653658938628545043,42090562382721712192303946048115227054482150836239208696762788763912208961828067817678460224138276183325680966165,180786691055417244786286724494137727510,862308671051064201331432165064861693410201535263346672217857792546,41468604950067456088615,233962301564917944991317048532981881385,455767690506018993347861036,2703702151933648721566110947885,2693930422095688636439908981296,35374384433056663080494796507847217,26531462013439753926399691637220583803683810118254873250336005436982396510892901800500,105262288946663110514090840460802215974750161441340379671894581,48253138119920250582408169769247570107142511227105798661031859439927192426815206910559253774372410119142661790266,211377857977181025784458311841564069227158830801121793353593706909585617540551415092746812,25962752021862366931282220647488062,344805887039256266279353926026159940030317779650471597643880765556965259725726289145294882997940257293160645549726272,42090562382721712192303946048115227054482150836239208696762788763912610397030346675880583064030433309191466752577,42090562382721712192303946048115227054482150836239208696762788764277985806363072243092993234672096558082947127875,136927035279870138867442555879521950280,233962301564917944548451073376585030217,3723874771756449886640411515533,204715715923878001794891252588375317134,233962301564954213651421278132237015696,29857420400348812579478538015906449,22068687851210498055109441380162196,206045106109543777467506034965490145941,1137511577891686624730932940520992638815472457087589014,6875602641095396278312464697156447805841918919314593158960544331340547,233962301564951795799818071074105236361,5877966123618708124673483716254079953046857996860332274122132233689994,281815159173355286373839906644562287499,2177945402286097666895687446139895498152844,285803330275256584802972368088396667789,30506011848043777960050183677713294,281815159004980933183323050765439998863,30506011845625926320820924791430032,36348603698803543262561294213356434,69726994851540753455359993325331476045202974248295767508523267891164706782572618792921068496578780051,1393966071032167244403434264433434308287382,28559851261621995177147189905333144,69726994839309585171932146959572112623599247109546113385812760098509139543074710848042356544470522778,4697656369089957537027538192333586997452452669626744078945168602582480683108938582866327485141310733600005094,1213713919274107656129939246300250935215156385257062938608923750044606423845752236333311295186455218240144337361062388092407113113971794183068754635783999656835662568461262590257232957874578234367]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 47712747784458149837311086391892517559959331499495048967845702738334432994172083827736467597577069357161634508707301850907846808813560328737048087063056228053305841983293514409241102073546710637239319744170509279132478534919963192017983712823091613702355589326598918349841474421928051088448579653583630747716811282324961654435256847154129654005330574638232189578341292882118004228796808882651154769924028921414267875073391844943607459625568451004778420436119586556081262027192083546065553003434332357814259389558474625286660006776324017956151882158434292860623117819760638470032975201399735779975674796105904824309851729406098965511182316972484944431333972076839208679429051877155654432806984821341387781045602268157396656308869214035917841343632898650914988053721303897872438681497410818281740546935237485221203443739709577131217490230464937383069944065159516507905703955585355481615678100748374596615623545054715482318684491794497775148873718683550894501321429841590788262900571206190555604984450452494218262494554769163657518860568197569963379724462301401088927895659771830436977899518971799391767370741537720508317500892051404241380480101061079348553386382476495184964501076967128447214795898592538116591417270242050975817949971814495737967516954909513838217201570605805811752247242938634576443741076466387400259155169058367114662181249423451356828823923248052266189489061839325153974851588106268119397058426940455649695578672640760924178677520536748512084157668761227330960182263739162979257657184791828196064597680799525814918150752074192970068489540423771414790514941243756799442022928175230108351633709083993585168775134045643165144107818182676331553533320652020867287596973061252740442574618086358787401333387646676902046882052534461164261517736428576593296445530588503915483367003580307760477975769122793997966247192929797214247960550470302533465332981008281194161953406853631770199748438775145798579382754037496112232185335902253275475293995267265613598503554200728433344425900387847258398604971396060422815998026970822328733757844122272991513183953046824609249915200284169198400198104846341274562384849470728562189169969131300895661883105773120397264486773500033835055588937120382951722836352156205662280726520181474853978736998302236831260531953930550338370578312146702863567060332740028743289630060289952166890176831101052915705255744269507565966709385132752996042688077496469353486564265909088988718562819101171704827362681372903739741537674872723934861101611418655679755993497775203996446794311066258985929332133630973205416581475525871069163541901958361971615631229132970659021286833757238336140641096133440089583045667018083838514956945889796822430024830991291536035127871629560721964854465741292058088080247689832087045774135886051217739400190736873380826746177565616065655705443360909220481845592870065697111984702281731451447884241413739282455515149541411030963599957203182556778933417281826404723412377719873952881860095368906643598045892006)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [30505942510102213065038216379014274,249905005610828589575067463879359110276,573444380992369418656160583818846845765368650092960208346004715353125127791597531716055946964275480861876,4679299413800329380182181946293317873498829972349602062218524235181017757363107964427654564309255355073043638,573444380992426457156681908243846069024957600268386007768076156806150703626025463581830444888890884070825,204715715923878001794837172006498737578,573444380992369418656160583818846845765360421967375676289441753405106687991661402515398457788771923500483,12683445696425184340967093130669963652166806194231473441853857284850373948240439639570270021557706,315254382391971606415476424570204769214096068124641116021827085501871633809878538203644188568761973422378682570350057,4697656369089490277631267502643999693331613233245565513583613667546382989865955723405082397474536690089565683,28536329025342663458855148222769554319190350001742336641462697713492220120253928709631]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 58972760911031422019186840924028959234988840444786684414054497394454623687050994202881997697324618038157814057183094516392765414813381023346498529440289741862387058359489127923370342171687611186273212077305932151558969582238135814614070065326393827527341485037394382408714312902783402445551791345477448053917295157863860263994313983893768000149062115988603253072908986506730357209650726587363962264503597282113016272748261203419856907687139810785489585378247589605713773354955807696761300193444062174551414005452175371588506464042439715369038065935429371543923672696467833330250894523853433530811215457598729790024968018337703728794923945513154429975791773801373087433494430244117039794940092964098201338600456247129816317588177543088417917839393749053909566011831668146348310331331905518645779263885291645730390060560045880078404244868763617723102293896922201532544022294862950257727848298688025618913439388768288480206117231857379383577623750463465200212277030623471023795786164900755573054965561146957855645154210363159749183863169348812696036018582965687032322447574583557243577268116518217644537994856072258333388072393582725146540519997152051788763521996681912502958663704101907387763629051990444090145107279205679701525237073554686919480328823035118381913052158732629249904233829382652211869666636563176459976626621678530835093505181588393981435928181608116768815106602172148536874902983609322340061775190194912846127612729061136892291297220869659253325648908535910663410414990896515479252924819700357149666650149709346424557054447253361190099595067712301214929050271555276839080647443003186650192509127212971250936920571397509174213998758839862569455429002773756759935101084630301149931688250662083478908675554803979519940325210910407345116092593291890640590669782805218098403211532763892865196954981992243921098699775238102001549528381357915726252061538485444113998491171384675039349392477087601485225424810445374482420224330546689493360147932643175125303177272920422972498376374475192154454127257756774709914287030119797067721397593665561986211648520669611430367713590572739277721618000873391818621078141379223617838959662224665825870355066366984420191492789675225942999403707250479907369207808402625595350457500208363266445243064826381844598845588357854882453430943094982843273968325394039719662579027135557272864349893137177430523798698057542560519387501475366624770972373985176949013620413433209098361001204813236290784076112999494025857396306421300748088474931846921336347955852275640539618542209439442508973020651307631632698795100761893238029163967038997852843203737788508476331276494158702712894876375741869894774582920545539141874207220653139294515805749388683081279754805532774422074200343947890161852695478535484)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [8511596051213470880781249185194160915426596067702431992368043490649930601944058358239400650972924,233962301564954213651349200745378914045,717525161574549329067330228589518008473068374864370425005232398080,200727545010068635050768679594825555713,281812644075325390720066467934923661061,904040344814216246511890287541567807235314452946591494,2308629781919647840565619933301245562068743,1305153123558599692064260925846475610854763935309635336,81320617685379923726515016870444799344606744473304946645116665569550383948582120829773379956040362698847672344330,227315350190566762419493051415436926732,4912455596463658604682418626317,3169272790188170816862733475599,212690516020814649356425727430185983760,25962603507745050016945417319390993,2896650335486922270927977336381814061735698,3644646608061341673967591005971,25962722379007763540757770020626197,281815889647099267244372945263656181526,2874765256281948936106044741713923188006679,30830530399281401352353118770601753,25962722349988821341376621411344154,4679299418722177576979073678418285380113703453915071604293143679798914729265088016611725065273598762898693915,265862475835275876673440246468148993821,244591987919657471765212120125478969118,29856905399157844589160423312858911,30505942510100885079679265815666464,3723874771756197643273661882147,2341300881452504015382672551962631566991140,84329412658686418166613335846362816556960586827488123089174191012214064561222777831659877611113082458397437599529,186358230314045487888251528052203195662659768557354,29856974723799896546075090159705899,8511596057678855227540946801748090843604105636550565847641445716783205115446393257933558494895924,285803573386873259675482277098955415349,8511596051213470917844668623804175311513524402006746622495578972962114580542626126897282170330981,8511596051213470880771297308619912186039977066040964256004436666343230800503749009358118015049576,28559851265248772599962280142053346,457051630866780128137436007502316575887494734744928381506094877957123121202675876758486043438373508363326407296028243881725981737035265016111145449796885784891368775679]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5701681665275717880930715258564785707773623031074760813096189329711626164382777799523020951954297762375027155956835010131533903604526222768198003609400048241345785435357179637802676595673005387261035681196621456077242352330361525010341495170525408439300728091565946029527052489234071645548023210074151171747286356832213944300076419263776056759880622917733189249211683894962460193560539887753430575686161246721058676615090676341810677593131822872723979211740674128843709145749689024671009388882536403837517208790658987751666372091443537230502046331465116953008646340218514516854249463922451340501186029091970598212065125435940120395310740875339843417018860042312064547083344778759494823958350529762737653207354109992214985305702294289705421907374976283533993206036156902052793348873410272101911465056284843718523114968410451030937569463676638164251099573953370803216061833190970416741048795147677657242114783148635534211035858828887410922145423681261011855826879921817334719097626307406905983701030476359780597227064066964212735311002820244746854408791916014328922887388129345328574869893096257783419220032071415906069108528985411182773252537942078926351350281063107660687354269879390345893210674460723289586494674416454879905136883997332686159449986678951390222639740013447872012599305765255748936735056069600266750350535284080015927937237458954467648637641548970641420906367122515351378033005665947415707907755134398884619397134213508731837212806742339660727766636597808455461046922916911806119207208675385617709858513421585426928639099104429859426067573941865247582290762440835709783453809591316974765018271681191675839608925874893041490772763415640897312110011299021084300105889654004310732314636333315262722195650730154531983060855892475388803277397985161671427232672178815310091519741088806004723661048181457740605384427802897931562760903053519256454446177786535317570217198258252155160578837981396085720040070515631350016343688880731281902304439553208868314079268807334361813483895252930525970522718596223184829539561538869823850078117119331223189302342830639659141819030815456196623160048974755703265540247428973535038187032457146254049936148642613850303774935476495645315058783136512725659449312227491187900926043954612426324990898779728368250511360615808851583941616635471392821829614428996645973162089376317730611377214458234406088310512427550102254390466919061306890601028218976716486204186903619666932083350600310255047496498580125943727842310410894726184911626399157827964891094423331542091668069822560007627839845915865785396266167699821440392657707230253663721831546857261064468736127328159886337955084080202358950179355253159963343677588433613630019251562872700220231214244236875910715303967612667015860035478405255562490953603276871777495579121136362957595990374160615802211095877682025589217604430353202729751827405139039778546006618889366693300)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [30505982130228837633523022038736922,133425569819,30505942510102213371373159853072412,30505942506474107620828778805764126,30505942510100884917547477791121439,30505942510100885079677064376459296,18423927198007512685368928748150323566752214772087493775217665447247233394308979984121417772048418,2814873565942712498890772699196012143681571,200727545178482882498184913062997467173,18423927198007512685368929300290034601810097593833024830555037805725540956775781013379271173087271,69145772936278731734951664150665021121594539780396906353159753838938423125392262131687544387377459970573118578730,265862476172035466043487901105787510829,54455112777958980427822,27422946905149826026989546490667056,37159692092101738334143883918811185,1898644362608628244644383012026272268720857968090943230473847662255590903411752126311214358578,1426203646406363384273394835507,21905774902143333542426947486851124,23853123972658047144816119916896309,36835133924361464179372770690441270,3644650234838854561045811732539,25963197755239945819331059543711804,3644646608061449760358647898173,4437010451524300507314308259902,3169277634155644652601455583295,4437086614293658086721343987776,3644650234838854558846250688577,42090562382721712192303946048115227054482150836239208696762788764277584371160792735883470012534598021780051435586,42090562382721712192303946048115227054482150836239208696762788764277584371160792735883470012534561988582301605955,42090562382721712192303946048115227054482150836239208696762788759892900966086898644822793263800020648725426839620,42090562382721712192303946048115227054482150836239208696762788764277584371158798893889792638725242306788900053061,3723874771756449871246443421766,29856974723800044120025480812863559,1941288267277360368392782061640,5397655544949697129464526446665,5348137943378281918468561477706,5556111869978225804651614347339,5516497788721093635854842372172,5149915193842761513585971798094,5120233650661538181613068165199,5437269626206829298261298421841,5358072899601013922925197598803,5159816296010221388152397013076,36348613619248818894087720539562071,69726994880060750308105374590985392753513761596592788983468104635824413757145953092012665675709685848,2693952182761000181303219724377,29856964829951874786153388479783002,25962752094399687139728229582413915,3723874771756197669658719723612,3723877189607836898917606006877,3723877190198438934259764469854,34400957528725801118401359754043487,29856905399157844589160423312760928,3723869935315211555790528487521,42090562382721712192303946048115227054482150836239208696762788763181458143162616196317340978566771281919704408162,15903310803448929840574241018224739,571203541923958476778699514884516761878656663991279561561889707925447495306390904716810114404700503941220,69726994863764462497251607537550045942028245444954831282547031965314384014178251723956358087840112741,30505982130228099313362727255842919,265862476172011286936547585587996532840,204715715923878000761675388690687991913,22068687872975737888951016173576298,4679299418722177576978576172975155650522797686691173457010643173685760285109113002114985031295745710787666027,5308116408388396331776202835703656451886129260,1211817838318201631243655005120669241237348753566099539605254463828699657205086173179301115493188199784557,1229689590450486422709072399090121498139920893220488384015511781661339132884127520641769473533559413416047,10293792992105164576379236551609014043826567189855197386989984746762080172278245972022957002752786623126577264,904032306555553959089378864881746533872071292051988593,904032306555553959089378864863612351303845885512196210,1287202963437332084736957993318950218541094544068845683,115932800009553332078775806349631824865820613947304957843131969547241568968752382492283682026071269492,3238703859062469961718712358038200111946279813065532955132437458408743932219629686,3149775534528211123633409841551527798714968464842321001950134033890666648656158839,55635704398676391731320,330041766593454182076883065,27422946905149825990960749471703162,42512980422099431470921939364716667,41945072953197184699051416328708220,45110396607160740651623356712460413,45516044799233774060102301738180734,44217970584600067152969677655875711,42594050639391266902549403782979712,42269294315407874408901713030389889,1039013189845394390102274031147535904853269486179788411483895093833668549615894978374499836034,69726994851540752848194439636741583642749681637582762535074398520325943883167605953714927120164331651,571203541923962552343228954878265503601186797250409735887972381833954749462629709616286146620183465435268,360820133009067404302280869855985762241053080371944321368251866140927003231634152180481289510971854446581779762589003954016854149,360820133009067404302280869855985762241053080371944321368251866140927003231634152180481289510971854446581779762589019347716513926,31072737647332144501893215534648009542250074625256776635518478640909118668062282959617210342597994371455226117766045965066375,69145772936278731734951670118908004698472540035480627919227531680264376485418739722071857991281485575442281898120,212690516010896621932307325074059075721,2901985851874472745537396598698544805814410,233962301564937288689874613543615078539,388070205934956382462779536,200727545039833596032168960623320178833,29856905399157844589200000361734292,30506011840789337598651277476896918,37402674907395443577681513712722073,2510225819674554232138777802226918716874906,5279133646005376947520297607325,42090562382721712192303946048115227054482150836239208696762788764277584371158798893889792638725170227203824263328,1211817838318201631243655057004572691328399644407720386731200818967892490714229656441509155033131921973409,3495972896744041673226151108772,99063210150,126048834611674762593449162311127085098362371861006024398328610959384991342135128566902112404639064260,15386820631307650831626363370512968127191046337552557083779015168954878129257429950140468334534860,69726994851540753759005757447337368861440117873657897226710378617859736115580487848694221922910707919,1039013189845394374722643260413051693440324952292600199784579026068620606887193693864316739792,9101173711790894859692167258595027337494293455737448397547401334456469698443719100803860379559368629476761809,360820133009067404302280869855985762241053080371944321368251866140927003231634152180481289510971854446575734838343041022490157266,188919649959316047218194938436121350504180707205335,69726994851540754001794918383665736222190698230652406572710294012478607313069742983113778873304719576,244591987919657471765518364900140163306,36835133924360283479665671080616177,8511596051213470717727893589303719475475675929439380884614733700968793170934559790289834364477682,69726994851540754001765262038441620361301770501953056449734479904388537098212422957494281711340593397,2896563935017990779398043879188531699065078,13045727517036719166927110706241671148081301497456006078711,2824649826625587333360467362006302228728363250896663327898671231442632467812755216293094135345510041552339840282432479480,24214367870761789689281446957577834885666017697570549687820754716824681760906292221213143652219594814794320677502565893863695923380592889,69726994851540753759005774636219520442431718122549160920522215219759793934451969711059282111720694010,69726994851540754487595548400910546873708556657635267789147452456596388760866805486814967089093255419,8511596058176785570229727631746175600457370914385033544005907718731054917424617539555775815459068,8511604211293923272271939127082751719438223521263169715724387437697492103881411563027934304379133,69726994908579253976721461841013192750159132755224913158642410042551592668417961356423083866707828990,69726994908579253976721479029895344331150733004116176852454246644451650487289443218788144055517815039,69726994851540753758961293285070239442397466615414561070094722943748130138989336136435183281128972544,8440646110385286984588085286333833747025420216571759477543837332126754198366913563963696949344076904905416961,69145772936278731734951670118908108456326569845781283222539244839407683975887147577489981932117468674449601569026,69726994851540754366089805266011249437829117498195460007022912630896904726277160870991621361991000323,69726994884134822260692826416503013930289531478714084837006353286124273503473630167399840824365785348,8511596051213470717727893589303719474672010747880654913069882786378736630097955094790798445748485,69145772936278731734951670118543858039034245644983884115009835044412232693564871417255267105291424120973624975622,8511596056187006957367524630856916742393381674256548339106753814088886056749544825434341011202311,8511596056187371207784816955057714141500911084051543790389076090249120771576370869987816987795720,69726994851540753273264427453793218766503555443133466458831915259836216628782769305405174759387406601,9101173711790894884139085773086563907114510698676822750023770533365425834529107289042496604802064946653405450,492563410275735563326034484223117441532955790832095622992924261452907280396750664702648643400214356542674546003648779,60127369418428579171559035109281809303697648943309795978227832723642187575922680833925753448015621289222202302732,74556815046991010890867390653125316802567255862230340806652480125913590222924831863042904373652454647109269954829,69145772936278731734951666637645498051982341887524588846051607472371244050127237100218734831713248625357754573070,8440646110385286984588085286289363252378410631799670992762258512891137798553021185154199329248412830374404367,7339766774710052659005440536463636590889306900336406269510525433284573328210496073240036023141859903156625680,68544546035087536803249569093855293426501600915180571734104643094609559309357684868287366518484580622588115525905,74556815046991010890867390653125272338404988732811298155394236789756974567250720257066313221940195608467488219410,9101175952629596184528893994489146956738123062988895177394927922256268376253923067366662055133658930504376595,561516921119457260562031934304588734103748594369341725068718257633729232750163832724766307876756052097544604470059284,334955385490157646476284166001124036579056891752421513838650676253557049397693248918452986357155434818108346293395733,60127369418424751382495158523669982018043688395070862201947059341873806118141429305391365483343811908503615938838,69145772936278731734951670118847400053444515812315050037951009873575108762166768217450862794313127915536938803479,69446386386874329200802720382864015959466089271154163784536067591312553216753979774252976840852730877676502491416,69145772936280098766654659501664420338097344467648330419212530349743110306181811365462594592207568826724727759129,69145772936278731734951670118908145509795125786963818765082808118961217470146105715429639929979052424966522904858,4650411969160730146339850561751200268103075818990726503213612306505666982446545510975198786571398521713600362776017084699,68544546035087536803249569590449962288271311823258466088509727979261384226344180549588511026120136476423616569628,135618056532604915489559086100859336625389925401910860939273376079836044018502927117825637881835790621,567673484587623738869139041511022030914452281437045257879130530672319953644437910838622080904810978242708587229061406,312081798542099955599102712373681361522709454177610672499054491033335604385285263293767212663607308829037063513095004119755759903,561516921119425901947990177874623405398479859094670865266497895286183018774356044916376287899200229671935040540483872,3416560508130987637889317391011544738899546126468984245687907179411756993935057188,102285484325,15386820631308500771536788533732616158566675848335550783591311674877215740314264749796818906358056,26472006130879286963750872883329520629010784364118683235152494129367530901331235348777,150108592584283914143367968634506146944488335338284817426142535635347085167683910917529617028842004778,80118163882995619818290415871328172201749202668162724043255244175327112905814538810454006820571345066696915394859,276497598014420332608055647049714868524,24989711416489013764852949767594286,2052702877929124645903210152585007542149425,281815159004974887521045105129060311347,180786691213895330036846605238414876981,1481004571746467187767210688394810408149303,25962752089563983915312908680470866,2902234423838251931440130062349815307673942,2510060994916229661596928086083300108312925,676029001627697357158609262257154101373408513221742370418637145185150708125745639521878697117368743313421864892735838,82523071487756025043726655845693228849238213702616647072085968991451486217049386439296973192326669717901483811167,25962722379007763540755570997371232,74556815046991010690598234182774714366045797100024604679499398971489895307588983509311385948898616264513414078817,126052639354888233484553624357320825415438838432585063680826502991286350957219757412514428973052174694,229281494487948726851998302697565748217523003333504507963545293143358793208187412496523628,42090562382721712192303946048115227054484138620070215791974087254783257548594122078625066646174078858466584273261,126052639354888233484553624357320825415438838113808031517761956890721612908144985589392087869013729647,690804753951345286863213902298686785312264847320097261706845472986531002598329345875925203552456167054531395883999601,36997412991305459100454209546625431,42090562382721712192303946048115227054484138620070215791974087254783257548594122078625066646174078867265361650072,278118402491491976680041072436264333584311760140737668702394745880235441820191663883283658418113617758923669447970935492929329155681686966811884673842946796011567285046353227522471,2510135429655475339812642766291024548471208,9809162813379557668365207738423880430771185112591521817034,1032623221595244408705463290735172201803274961828315394193505950848796770180292818783841432761515622113757,30830530399284353119661683441017310,30830500683885788332508126117274080,30830500683885788332508122896048609,30343732759337937568186120579785186,278119082650044428326844225148476830143089467924667251779976933168090344082115119170337335456938780686130129725426278263154781115658912215256924848135771113828358388935805573898751]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3071987890686596666652742923945499414548774709818212872865498948123505872629728662938790378314033046653743086089975564894961494545936398955265639556546105261438922214743815434492738520582432370317814984615451460099808928320061567092427068865530112419335486606547602127046185339605889187313659011100331931244481924635148702975827027700622445225092003095402538455207380628348828404410599682972924807219357605384348297750867174515069643747837105515729986005259214181616467874220007019190569521936580576038420471963107867084772493224690645516189566453029352122754999428284653302030181754752086950316092581846127375101832369626094052697239575607446416340288590005137745626464401865411231791108147609642993561722910008709842136569283541793281039825480006084123753039403699583973329951607302466586431340588572246293865368246503045815552925969894996487417302036644934606917820701037800418615838530067774983688315426870867056502558742204469362837956403956507377935112643825742509098061570042573593067577209964893952540271583110516202446902090876887290445967540980432099652224674965109076097376705842351492449006786743114185018131875542657557926555628356513075997682539756703428408477975559715768118110948995652244209870091189492205220235560671433813170878642241091573998395874480918983934365010765996322210019704573354746041062800217592866395867103205693902010475057039971603516374683519715218966447702659769452913515062975067916998119284716918923266687361013006744851099471104054747090576734391970728743558521839519524577479278532149117233067992324640643789945859995400706075219840146648061980268574096776929560701575997160181253373015913532026953627139513011422456560130581866842372260016856555083567522049258758842262756515759141414887322319151993496334290256026248281465123587452777210212612690223691816674250307090526314135293379578400484250701982858166081559227756673771166496790686119525708540220322639381220315471107835455379318475786843672595544855498210906822172838598425617574097047960433157507125185572378869550368284127490723017989142324506006322123741134957862134275736677245380218847101864354359820077146298678456936797165780693415367823573900517797118995379869659359964487284896198163203274612413807735271458588248978035298639126196318139081400420529048915743222370620848191009248262039657980572896608084896341092184853629898654124485322809705257135035195213185930499509433861603025798651772047692611521925204476656111582877484738467167914075999748402805553137283347329655454213682069806349068211052000716776411521200465700597927062877118988803773378093641817084864923095680618637218821364368317695006535953381501748820674919508570747339085134027408377123644494735588943180836334611233763045922830952340303596141023906307197570528968157636195742584839194032828934879947374086470094340402908987754794097762729702839459473919806331329815763536027495164384282612772467744040319752645897435458554880791852761125652731944660295871045697960827626888797723288663678250767845574712053226701696567413479074349159419710201060319887980685352261362682072336430775462043906370287251387463579234081614019481456974711151503975744798582831548139082492989214826338300566986042517561207745477330762984385573006621483470091929060912420393307112125119790632728685029211952033491253356932351828150653294533377142406211584443973729954326581153282564184808467523129501231190156366232347680146049882837158580350108839736282520282307655834864730152521282984461781438672217433652145491074497987915195276862562907109132054394468023550054636838773767593940228704715287593151210359091513520841721843536479062372285594521671572284)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1576288757920200768837226143753760902273575353310562686554677190686996920878845825685076907138944737898526545638492765593231675638047836830016216,3169272794910591327533938549545,15387285077501005064032424848305764821220561293189456972383051378261915638201292186205088850748207,15386820631307650831636315247087216857782942495057799595797813096808054154474589281240878188602172,27422996422752135257797150006944575,38097183542723329057495089689990004848331114025810522571107605916900586063389508048383697256615114593421845722897256332501893,69296079661573796304175689778889080958773154316442913171614863240935317176409815846535627979197598639273124406179,69296079661573796304175689281322951646480520960105208930028538681828199049383696970824184918271868450606264984535,2556574093657024062912467408713253834564552338930450389387468977220555814052494281014490187341565178095720616338195768474098691318775,20943454975237184194706222446716499670582760979168380046854412851562343737242871347631659517263730402099221593216549878789401751813465085,353585032710591020750521199868679037951]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 15598821960864729856312710504291474956853305219804286172076812349105757094836108193621859133238517205784844385867583659072969810611873876172069526498561762061056569290367246217749283598375853995792904187249223240292793623341226844155879981802438949419914881771995119994152097539857964615994659101326577979510179393228586122962008687968256775904781220842969901580562867030481906685972939217500626440664231009999911666153646033476778869466831809869513060378683916400962052651454179360538722931343755658363742670026430998106593044577553441627020821345277014689751199312486770409640028210437831810482197449657947949459209689378868640575649111160151041694122703117466470656196812124688982938525697964208744237370653782957368456250243485651831742043769614068573544278538852020023295724299022018791881016443534026324319925163501537881834843910127874122112517632487164025702698399640510086630411192849747932279015303635276838118694666984841179973673195651157266675630591099859205538738622505854104026119638293091003954734503047256886256186808295034980602281680349755001781714576518213805842965201804559938208049067721984575561963924355331893029841859504932522852318611676169299634031963438136066669474705878223829312317647589715260983794867690355235927918437582274786455881261195698707718990744397730719627789429109253736563928797758546401280144501453282089720629890283805429635915157744716892559668095781004282146202512918775128291309821565064457012756603198148281630665842382650570695089096761876448553260726187110305675626592131969069456087317701886747812092583349035247300956254783552775173261061117192465846389800704639560504214232133975191849656053879579969290531883416054085153941687483487897838840910918891539256185655722252224661122038393398551112675608174280258885196594938462749929775706031006387431346048972360604049748420385974648004777420349472842695545914045326497277292112873986691904416659286757912596836350102970897560559344317332981294487741210528428785464787404332600848381645273864028324308332853573110674067815361009035647515966257393718816037276115575763451937576891379229187245932299630690512236367671895692981982409431842202983835135551615361847560073714234772864578134729142942625113543766977500278967599789225281276521503440899384472353781616785670239174931029030942433259436060419965097465091703844239084630833206423468522686164039318321244947508544468011506782948092399555142314795729905306784480866250434787315703176837195926464027818335407937259015197969313076723047566672909244048962188187840498606157429492068232429867829883164454606237365639872894509698486603341342082930883924641324245436377639592879029713645642746850243550320989073964488449950122482363415303838450004722659088425240082758021417811768483178432772826307227176450863708225408655900478486811865832227781)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2824649826625587333360467362006302228728363250896663327898671231442632467812755161844591708919266261010913289004642313220,30506011840789780320482649636119592,36562082837719438839531312526001995486586093212028161094689839,265862475865004574750264601492279764017,33752148201164298551842643976758332,198372323960349176096525222251903888948970492621706336033493975611123057463070928900563464291931441619688069677314005467042391800577265869914,4650461221668475619281163230873675709350576120235902503559248295618775206847486100996570533753195816543689775150054614121,329668097554835392978500526735466341485,303082807224774321836418643356385813614,9101173711790894859692167258454218728896196195328777660907474652339292586358366421508540461747164204186575984,33752148201168725878515524375946356,36997412993723310739679069849527476,3724022260706406862393916007667,23730502895732331410953005462281231286029427963,30505942508893287263437985714709774,126048834611672275612683168731242315782729785203222891504649805082801619143668919592283849730237244725,303082807244587407241656753489784874294,561516921119437101492220470014375583176623566576430051814896929146590133699668650445772819433234594213808929601856823,395289707478386692770086446154468945218076195590755451187189516481151802188263681634619729748594478675918654726579513,4437085405367838472092169282875,29856974723800044570458016686974281,2510135429655475347069740035341286552413515,37402556055479675166302757453604176,126048834611672275612683168731242234897950056080633768464357807545276831251162626323308114654970094937,69296079661573796304175689281322907179603603622267738876085394923792397556965484811549249473845686202292295017915,2510136091185794254192032651913782892799428,9101173711790894859692167258639491499761422874780099655790737491072125372555325077395012091818407271258498501,567673484587643897938950534303324755149577649664559429381262277740806743381413252992832226749458878116553196986017230,567673484587612539323807246592597255615304578690122225557336894215775117920594702907411820571181149790998604661499357,3044703405943196821929712687245355794679407238424196080602930346063788444987149788336749201340072770229354552294269012660057266038271]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 452627306851993725293692929582094957520713679739601945775975166497360826582785110138178213659422141573467195680549578399459133037042271007751115362664498318846309047108730470291250588806483227629955995972034166904119756975363477342771277270856872216640191706884616444847053855714087941475042973604591094719186097901223876429868664320401846181757512074846025551283326816907100007627515488445228368512499615690096353012767849243819931932393132102315564941053585166172292296683212520566527733072516437852488220701171424983003608724018045205519841842978714373088933825325957167017742532225700578212108844904755013623440538692363617810153362257072702260512311698789302030324553096415983101689334071301727331790863520510750503865253228024466994786956316960851578944240740598178971439495271816450619365119220641465859808659261401526397359349960314651670985438850698090682244951788590949123219640147602128547296678161334948401448964116283216558308476485931002422135432345597090259554760269960818205884835394658850674948718998356848986730359405699333411462604777856332918854084493877381804005684729337030446091780890016537002781778361178776311656817236667011509065433238292151973737222248348270197014523949354375079071345669038682829214469901772998582156985441143003907524405538718935496889240655789421149062483238331945047601024877651778705560758352488033131456961368053314332685731406197261242488841384618805620463125125977924018261663554366661122944384717200196703263227827316313921697964552502560702560305420728781899220403047008370205117075523835378591084265789523691922194636721212434527883568883014483119414264524825922853263133350851423008310455831384701077126285084241283326957704439757106625808102584180934208615011208456918159620772029798725079160452704344346634522408366428541953388369651777027750003276451448416501267023879028134200135601038066958409840279233811675082844992784665144201748627999585662980695946616567335154809816610936947077028138785299024027505180046796163353585428726061103176536811227432998992230195193393830556408254356064896588529377413884160417078197502183506288904232126312474173225117676307063292177498589502381610909497337285972529575646034840396763638078792156897390607592351001559960091213498810495007788374046028802513658173222188126429280891818315505102210028309276556370202962534368479442983986947434029379667023107424519949446733116849227810280325016927811979154292340820832744148439452262452314730995836591367636295539646006895731727639074854371724057651117437859390999524114604726580747156220317262573350127531472131328064662545959820268091676434901267788224779952820428738565592986494343236435774369058653912202911322420241398689848337021353709150732912676978959289373693351195928264080858655984927790069702385007199564567776882960245752783729880696477512782991346719978694269628118469853675059016461545602186346585132116)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [29856905399157844156814854253356752,329669233399483758415451884721966327516,2069001871613459173593639282693170227160797,33752148195119669453769498103228126,5239113378660911505415688726245,2824649826625587333360467362006302228728363250896663327898671231442632467813156629706667686562057684481247510789540128486,12849113144633727326005057152684118721196913062256237160167,25962722369331634455210688206874344,10142324025361441522929803233076971,94766933740,2265068323340076680542426552371980022490861,150883037255315317555635079811276482289,138253991913213185178547718289151764211,36348603698803543136440712900683509,16588313339013466294998831067500784164553494309423346590267496248765352079286895556432705415816954,9926833213546953464803976063933470950938877121100773506887578074631338341787218371873117852783518051372115708,3644646608061215570974169540350,571203541823821860264391622153804894061056432484942189510403182878014361289470266028673898814378384402175,4679299417081505885355381186939035654445540535969359537107637030189426018189556116245874929869353312952887040,4679299417081505885361349430026370386475605920346228916598637499450276513075001918683419669878057189435877121,4679299417081505885361349065775953094151405122947121387188842503998994190798841683968592843833503713459283714,4679299417081505885357868167415966042247647663651852428961270463010350753164524647436319265658008097588881155,4679299417081505885361349429922612532445795619690925604885478356142786044667146500559478833894958182116206340,571203541823821860264391577683310247051471660396457407931583947261614547397091456531053803150303853389573,4679299417081505885361349369317967504421572454113044328363671666875062792695641879564281865537298276773111558,4679299418448537588350732186338252157250227787393425589884147834876606807738789891296079759978209464562067207,4679299417081505885361349430063423855031547102881771460161917052983770772033139858341417531461807706357212936,3733729920869101309270247450377,16458891953818143569227199245614054489710503696,446097317110909466358949654,4679299414620748675214311196528994041722996976643642560369322258997996194318605333047872574307253241132459801,4679299417081505885355381186976089123001481718504902080670916583722920277147694055903872791453103829874222875,24989711411647997950219589423769374,9101175952629596184528893994489156908283359544141333514120188669151943960078536732180991305315386936023688991,69446386386874329200802716901601383323040727748187948082419308556197805463157013493993434164592381309263764629281,29856945022911246256150563133105954,68544546035086169671385519760025112032573420110176172171410729966639839394052328076040162630008538972847069046563,30506011845625926320794537049237285,40567315194272303165123300609861415,34400878286054996354726196572104489,40288013329350044788522,1898644362608650476725516576735793594349979636169251058310903465243886479267881645632105228075,6917763029367879500874520047328560246294267964836198498002056651720976417275180991624422692130549078905956141,17201266128686773403024485774698287,153389468671462411465957978617736016698098347702794500538911868339154232482532060635780087028867409719,464243218322077031391574766329720269376965739314069982856099029938581815288400140405401673913254176111863289725691707,314022468269594011087396445632371053958407038895969801943380650657054157112429263793956433429152516634654034446362431,5013510074847950332336246410714298280276114364923060173817366541199378509530823218476350485210720320520020679874354194244,10073617124970384774840181791980525606384431096253989180219748568601748688537374871881551144356399953535575880,18824324472458768444223765541562187,5138008103359584007849602789076565802549090678251856530366551362782252070535571581095539104787475986248738636,69726994851540752848194439636741583642750284239349359656427726756110571819143551779837595667477571405,3733735970368301969457898137424,42090562382721712192303946048115227054482150836239208696762788763912610397030346675880583064030343217407441610579,9101173711790894859692167258595037289039529936889886734272662081352145282268332765618189629741096634996074324,3060325610301572770359120308054,38332820833690675181566934009489245219203395059397860203217460483757953764806003064549200737036975501859065276247,18824324433768419273541641257101147,45600675622578395653983,281815159173334733749390673818695247713,1414231471084906992175487008009750563058125293782708202750529752592284895867176216720838446908989746421852579320836403142147545605992,42269215117471162128203851665418089,2978036810526817799306491444036845217194144047575974023790420808913554882537229777112692765125713877891419005228799231422029866575726,134831242885678234715287371766528706132179909977974,3723878398533656491556548159351,37970849813664483375029323817428857,118666863415537070398908590057954549814584189830008065126480248450297336362132171164135586183955326842,40242826342711010456573848172537723,37484250250169572950358640015124348,289791500822561956476607513468725766013,561516921119439341236962647821073181945065916344751831558718909547102909772832948922195604741861205324759919914755967,140908309877202263239162749585537902464,107677697782156332955455546982673157297491663838976164132890506,204715715834702797636837746145348462475,47371563053654512609164,350926332983410195683655685715863611281,26044713632156326664020482336892820,29856945022911246148011396324304789,1481004574261951502112378699079318522701718,1685199085051895914015898220603048354278323534860921597487499572258714,523346227616679949755325153994914672626793248190145702911106063374938417266762929226776961140882610292712699794139038,523346227616679949755325153994915097726424745154131449734445001631384931335573379444042975701888965218401281529456545,69726994908579253976662176291323686858102264263780893026696205408001470093200077446012076614706374562,571203542291081248576816548184856464522230238677202773843387888665076188982235668415557912931339748878243,571203542291081248577484481421548822861185504323484425672802914152509059521069230301571317679560631363492,374189365104777905589210038617256006048644514963367845,1121691651504742548364223573884229615888298,37765394689201061686731436988138274636723392604148186270525767325601867997061181999443722359749864354893596665576560393299886,348932491296809660466281005539713427376,201349228237962639377797963706859200430502043554988293387586046071444124789532472464498880447746720674586151949735219037414812939122626373556,1132574708316795968929658889488231364569014,25962722379003040868005932969011127,26044733439196364627935388213487546,134831242885678234715287371766528832235170915526587,1154320875163365297010624036938659954206654,25962752094407951443180841907824575,388068877769407265973053377,522114914923042623100260612763336120093234830903152483614560174057018161288365600699101750040653903960514994493466563,69446386386872415356418535247430212252098494917169001086913157698508988495310426868366972962776039822967498188741,16415090826825213277970147000060749493430134728,25962682755250377268992095346796490,700482399175885653210298252422379993181732085902190540,1329321936701106867500086748707233033085076530002442291414050061012109678258475429147493900266637098382367304059020117091621292842480656769624014,141578684861917543494212716291667535823,1592496034482283723989679660303898511427812724248225744,117293223237729331958773604885836222712803345147863,2308629781919687463113195265973909365991391,21073691100040983667569880797980255841197350882144462767586819076551077669669355541859341769946517682816534187671249305577451,271533972996406680085062152968842339473720690706506877459586549058789530981153487293866175702598600317175286129121709866033372202382019198315343053068624811769559243638405727365119]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 393538914565282507313599857048887485590114683197739414874776812236286774609707151819787714091114406138791887108743548936583242289198868963367202489219049903747151408583607178365979146187962640569189833314899938511684334506130548371044545645823899722334198920002984923668314578339910060382890152992644375962819899368321139506894761168027055394045484301915281804408528501722749400949775166062343884282931153362800283412545433338001867908393427008056585368213081140082752239165150542599827711423509511301422487844682810817670381609172576786613545058614140588917520774775923712977848890530131304802452613768956596060612120089023508776969816673017886008684757802063008428935020964793859284192907963065807609000502983013315260586159541273386513502162615970407432686037728241245955481100922168239209040300236742566287043817891652173602114165617542626362914688376713481072941055190000250566628853342334786165606223260249674848514463063042011445593989917892485760636468804171624884252393709070799514351370151028364581025936936652521253728543492995973644789718396081930361469750769833978765976808772638138317527767454764834930911057093951960625829331178458705225112838111731387510385646772827636289646565618708018042454938856209250409789598341200841367318684025682811217026087909154926530074464662899594932788549609645567135872544123847855280064387402092029863830875038754488438387006695220547118692500308640419168492497997785730332506587915884886246582989869536994963770652591233180458757945142939306068731436831819220336014249525996763002969396583677311565401916207846166711113403212230645720276738322891100309419873635470099819986608382612512972783551313254349300972805348080096321877096197032274925333567870113529537298361610684919472062462065437308391740290398363341101885116861100278668589450841961205126508022025781037148845406961413211638980897961273137480281711726241572941856236258318198854320564806397226487234965231387831214758613414093691206367903335626391203943123377792872805437214708748909255211487939761650876787746693737293449787841488336679707978339836862640153751639424671627846059758133581659592701153799224724378090569990775190801501561646151574600743087919055047828720085717005475280335195216539827263019966889950192036045211173475334015523540021726759316261108129821838591702286571399313697163992640676371769162474653773545881795475523090003038813285120193432822853895971692862914731674018670142880406413229329555340690670862781318839749855248679134600657177679801227179693259533230425758068861974605871485235218275048813233348990108683141897813110827253407865730199461553452430640005128454508458571562912381192086080418606202058798163675075021014073865583411222062168018371461505154621991714671623614110179212329494298080948752920705927811281827275590284422355160142091984431647465458360293193137143459502216833918968272326791389272992129655214642040567658924414395742643111573406095872670615572286426250827475818234978951551682858557921071506003918994321700551633250250442573690848587642044920993687752434334976312690598760881506487990985583315426116635382861490785541222176148043719186439794045236694472710561256177035088265195760356137850481118768757396539313007656171073298388737786274188634207071412457804448125612099896261)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2572472058110471639107651464597199199364910996355525240183937875555551473348310002668376680871957915075561296210805499922,117294695244824059023558765582905348122254715758612,2308629781919707270153823796044928323430421,205712778838913311648423129355998101982504283548446366685403916310,4679299415987880522960393537035340720302589603627274654980542595564664324448753949276938792528316924948490264,7358114763638140117319162717192817708496926688262625501527910554934188022121823224809986991746941156119914523,3327632183596728799804014874524872425177591161288744908314740882926821215783102495,38332820804573173180710063900657490733511246511567764240369768699990082809030257470894551360340893209722158688288,233962301564951799341646976434484291618,353584464723875827563219733036420638763,180786690877116401986188172019386984510,1128507268266659985069424038449889993889724211835480248,35421207493800379328706,9024147946091566040087064129946553873002416755017502992606,9024147946090807727622075473780297745745379743803032250619,38332820804573172913703533281666760724356871239772921210060170539977300176648716620681507317422209999472913656127,172477532835062244841273566764274415806097544980801,1110983119115099467690468077812353829338862040930331017812151848865297808512252386049097172793397482727746,38332820804573172913683153472215518801596986591049344786684659911008471259125341698869370417312677031116779137464,127616029919377287749315835185279183289,2703769857682865580741826783677,426754503997075399563651518,1742328805202746953412854747379140766771648,30830500683886526202271074499340737,26043852017424731982219523195840963,38332820804573172913683158445994288175414407384448594107062094951935283638012898252012171465989103519610699885035,453161404079341084114122644305123774277218598596943686026192058808736808486665124196472961037022350183933554571979246,661293235773859463294478250230295806329807449173932267625504604708664858020921300077386039124830094466425657183513087]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3997247407691809440731028534567128606786268284493787896449635473814770193145264956317773706135930465693233434506396839295536624905561359778086939050885177832623027444698033964816765104431771642592854110991038361210807661160540342179995858790816074501168736107118189699333452926896453738239561393766937408802264715873172863873643302835282232708607508016461710370762496679467226186189799932559753068337462931560884567191295600973318991198410895559751589306589147644590573318431018901818907373282688552101213516474976926448922115468320059727384892574099604201976059718761587862275938582551917051229881994564304502250911430932743069716511783028503938065035928350160807804488058548808338327723441981162764187049211128169990585806706542933634096365601952359397429868722090149217684292875707131904549031076993628733709600558596207803266603413613222222356174995676651038041310961218031052870494501302556007931775481542428771582820851229850969280607186602990788231482526021990238255762560725556123855495846915087837857465132877598251833309197320333378114388447175123655867484747876182613353933378265470610309387792456663946889920565073906151211493033932006900575626595390430736643661473846832059781175388680635209673473617869889554896549954846357437291933669049600392591104495504252217158010539947051422604901443915363454494046480040988304241051328372084037023836830076017972708330986540793237010989013932804873294605924700545506724485145872281514232501316501764989347417080717636863849104338146573281785612251732628613438239066661720757337163606334379117857654032556397992864837347341151231715562985759136438645502709572262579572769630468071279279973926973562138975435015129661049724309726258582093955218391873431226611027809620830076094910701505417817163098939779029148119556972037033021239316041998718060882144339338315890662393712502192235022385982281697397752231192953666311274740174699382270298283617264920706121515495139818160508913653756231749939806676151547172834849634639028198484428121758624366199705065088681044185180368707720295903856473437840972023631296873620558065704404045982854478030441035257665346638065463955193101676221218620432702404673119261619520607611796330042331731366049601677061626263964650025272956882171156727761299120690256838458367184485473690678391602371433946237876928478562933352911405226486610016897866362429289206319674554880786867405041938522909840170163108398462859635779941435121242601413650913219533227767582229332433729215549287752918180427983081738284062131042647018096458434146826361309169903977969706720608791399587901807991569528177995215748315939228219572457995490108343252012221325489401399719837839851965846964493134500042626668489475380429195950726362221115163875844034999184354028516460496393547341376355688185837230754437626521343939906636487249948223508330452573010360376443847883575072862012889519212999549435345048508787254664785088533126706269172153877559156305)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [249904843351555391124128105038241081883,16458891953818143569227199245740157480716053065,363527818257232262563587914957687992420190225953366017242441787606372777255935552018376364000970006903615540337996624869835516490,4679299414620748646689838070338808447460569652227703221030842274292955496685447624811518956016115753251088971,4679299414620748601865596903083052652354572667738741912902592580892972693503934774001788508823969345495476812,28559851261625537006045940329491021,63734730825566726452668531831461928722318704944232480909980489997194599766644197162798251773287705388499592292945,426767639664309891006310998,81324305640115875454015576422310171779418137893999235550930881279434850771593777967269860897936583002620328946264,1159820562973945911116743066652889692383836,52175931991789437777518785145582128818547072694612809786804770710709853262504548719523392749875310876935530008996250790581484311468455903585264751192680,4720989580845660828899150473851861420692957584877403350230597332136174656047529021584916339404303491220496721698816633452,233962301564917944548577174166419581549,233962301564946960096413498573700246126,1434208612859531165265963044994771929979282520007476120939029108162634237112564829601837197948,25111423198109535113332885581654124277511383157483258131884671,2595534300102185014593821761542229409939924060762795156137483455286925538599493059437096648778809843635102856684947678393574292040325,9024147946090807689510450378635171699385282889940545579654,2783179368958860153447034432146,4679299418448537588341281162678465682001580261176197592103690954119115340745602824465223983503127087790795469,186774708487065497145097965604539247315,13612473132255451518762839157568723131434426617676495513721646519083309563312531431475703419972450064579847146374980472593444314122760943314283899607,139937897583502516844676768503208266893892909841008568084960418220813486492539436309171492314132280705437230929842329407918272405776214633183,35421459800942292019944,9991855502709658122604060692236864115295431407,11585384212481979188521294394324362054522252696073677958803372472384616321059410325271205977280114004778307651655261262256884365593258738,460617562613519507898084087,45110396656728470197317215730117368,45516044848801503605796160755837689,44217970634167796698663536673532666,4496472679249391230081975823099,373574903601266207319239420,18824324472457735318339504377703166,250574081778457597195904783995239508735,3169277632975053034082530241280,1110983119115099470177266511041774415841943872677155907963723255255168323995406966628762814682593157556994,9101173711790894859692167258639491499650994933231450635191781397275692965316107333840285906935806883677711107,2069001871613459173593639282677774916889349,3723869935167637605399876250374,16458891953818143886143477998843836195359795975,8367254154673604696214052705081190433663747572042989767002943403772901443093460907893838798057692289963240200,281815159173333524528423154010167716617,3179288749901899978995749661450,14318200103127936892524263376819500503204473612,25962722379003040994113323095042829,265862475855098636584342330034737359631,344805887039256266279353926026159940030317779650471597643880765556961971168598221399739707832282432061529503964441360,48253138119920250582285943134090447414315941844574640037498720273578100853059531449538538810486803303959890078481,141578684861917544822378289598755253010,1229689590450486424202438453469671123601879753050504784300406143455389967648354941962602689237397915577107,1256566527356587472702543524366334722146797752667870774779050783177273118457625211901986122542498898782996,1121691651504742548364223573884228810582806,85508105368150104151647735891403807691071281015576,10073617124970384787066376721553359595802982841105221586252260205328771488852277995659134582767551283232779034,1101580559825538052688241634982946502166177450197297948,5738351814048855271098763283863948781510223906521364048669,8511596051213470717727893589303719472663142009180980836635262741247579545873938096657514807536420,2060145019191591904061881330469,247185130998692904338209706948440782106871528207874393279675786503029542827616935511075622,8511596052705683594096138400843883512474258746998281795669869818393361028102201294937245328091943,74707121772288535850296947565568624790632894393349501448786387989537969964138532169145379383699241500126908361512,562748233813063229422739699306164303969195374135235189992831345198900316176188785638918783858297925361368349114739497,63885037550864251679116840087269909390432708148697686735161728395237060437597796477993701399742754552571754556202,134470283181839674740574602659010215273245878823723,4679299414620748658918023325100225641500602835765064566532650511620432876898943421746745898005911681596762924,38332820804573172913605741628962743272854551591666987403423851571903294557548117503264342273516983631928832928557,314022468031063432508258235424462792891224486638935960808848192077031789015434178587633967454485519415439642035596078,381802056615442101325481731722710793186133885287793854936458046255,3000337306230703583028882201118159026936780407077535275068548120504293257190220530311839141990041520388822149401071805257522773863216,87588520700018228645897998331171190035591585080974305145957169,19808440457300944142044883202124134197458321406082869455995171741715481036404543215816089806781533646171179317109421914826778036856433458,38332820804573172546523715025735077640399798820766206282445893699872209741687960070022610305431237665317885946730,38332820804573172546482969830056367328088659294115773750498038427425201894824676724196419548145443923119122263001,16459071642186876387295521959653350634409798618,314022468122810099663998449282521450156944741475127949921352439048814584082173416353351806938587087359540661619633126,15745006755323924258875883222198601303625280507,339095620627017867004751071157028489629157464571837544765914811180237323711875911204047606807742130799572699810984924969843224151133582929636894673416624255543189548031]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 15599308615010858642687112572697661692462562872655448357432881206728835627424631372484619720845262599077567357722364902054442951362492573490217144640059987247502241507519124209097315726273429426762668658133986078076332249194797221810845430386814330243769175874759303620505414286090290725079424627057517356638449155414358297569308970337666260092909307086107861676732582267969450215499771298340413649788800015133510695968633301618931692905544855509269043457329849817168330958145570928654158132244304446624818424471678462394793220029499408822234946408636568315079858679036479686648304188698752224269600375633139982974429830010642885065104425899447343929748307742373970578670127527551227742373131558086041077470159884949600982977363126845012081222232419740518824810233377682008079364657691231767412088847897455648170485439283787916660250387383165857654685223550779860607268197766523393476475159166906294557985392969216026023322915874995661001193608843646993277445275597800735788317689237740982382972255262936143313390803465094705028580985649918745970829824177661450440355951059211785566102915484168608169409477793247624505300760796013143239214639118884642497910959745677831913400755462933751354962117612498012814008919381166473343912997564402347551549981374561365491076365508710820655463958644925921812096176590372945792772168721750806936036028780476559338763678399780167395541951254355725441422400867585768943394411206116318968378933973774057862507964790901331994492057033972297772674732582226531185346639540445909861081712853306290645870019888884875925580567207857120480357367339999326942342199971444681637061332791815629820119200186471423704598230951141661785209116056273651188551080790360913047033949039166474487457099499331373344443256560915314895072335927248254383895865140839236058542610233325006137827342036931380757770704319806218134668267579558285267518502161830904684084032000693425834905915840475866955961673915792350927602586573143297179496428841200959697517009070606537088719179782953630931427086248129227452402900436946261961964224707333781386412146826252536124488356211450111700427239775698258569277611574924643226672394400837804677196945357319713436508301679177411320954803011777873188930764426422574194208624798703182436169430069966988577688382595117909003331533384778739389579521840538492053045411987216826984522457727311679329755426970093298918853286132997871497879607472044362748934968214373770480263785826562775797772189820033417801006838299932122285648314763391177920053769511714169451697592130934566893958565071130792986209414001474858282285113184497250404670742940363588337865143351538135757191402218236275542832814377979304982231985895359977972119851304104432589690837861789436685489704788993906366996577307760346833997256205601719545177807697872423552104575528561334932989572154951847509137526397922073762729148578633001149425120807476089862518947001839899402714556803913886364686512809233747283172549051287131129117553188518971766458474868469296286708287484290424865555220981510897481038763397816138216731752631344999545782947601187582938480858544187601505385224254390814273031159804641891179006636707593978361049183605146016739017712379104435830160202504374354481898059401272428)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [118666863415538562368617819417881015961328630292528366494932640493449657754062850642626623784081927186,2896565264570584359434665211514711220235529,14604483842678171126063670352784662,4679299414620748650766895115952593961663935508047512261941187299489080135550750509612576988024858929361169688,13044985212682235194463332020877268883933858756115729296714,4679299414620748601865596903083052652354572667738741912902592580892972687522084106056163311218337031932456382,4679299414620748601865596903083052652354572667738741912902592581472802965676840420422043249323106922915802560,314022468031063430868454349657130586743305843815660216706371700006143430134995837649132309790438936121544225587310079]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 36023359267588862567915556443238503645088813352100934222638783060597333333735617340543332577254733877278660934641323305535138196289071875209715714479375830081016513403684276315103144080647029913616067494054642722503751425594976329992520783054382081213843405231366113950364301490291743735046927829583131667950708109439911170328526700877656177041995286549552776276439820488044620094479736465628078472600282584959503021374856444887281409982022414806987101459388431179789262893377559761760896695265794045690573236502603759344135624515945666736814287283671610571662633570789598704853760786292851032792899088658869126131064988492349981665674490082264780267411988271854969733665255256628989571000567617254139547674238097102106947685970331328066048601844979743557951130742644190057645097960626535298289008442886319412834877501182635532323569089140565052114140549964284743080262134030818082255461205506289440917144929749599708158507637139657461277208999132676907671808971455787865176478643785253178420879776798091401093365724195149424761293492094161567688111561328194082128993963794878676009423417038389881578799600704540734424032771956833263476169929415147286297484254181385149501409155525420739436479024576814049920756912478725340574500518872397277399532780552666063041440910131455536764058119900420713570195796993712926304753390415092597561014664807218778100529113283534434421980844722892958406850388316484699026043246223491583303712974194276356586639799365997134856659319669445381985519498760636202308683871561379006038559099088552212102682823754812832224501937433115510721149592237916811035858827932123381000654809205665553410952011711238419908440878511802656894551914009383214941106314848315588559436004289667332420217788941503016416408012638741363261325451807275867818188779048875845068940236427543852864284425083755689661518216225795653136302753852986151524111217814245093428311234153629926998567642908280329767545654829602409357914512423733273352415340990949510980711007329142302972549971381524120941889702813270418492971481951687032792599779843896795053856112483165559269069697837504739502421482283904616272354334504772408627309285120950840618445400945051334552858620011976073118943171068917809514188764060921251773475269963026405923802452418486479816552103795063931313685349894502822059264796984244114905892818067712370497606012636942442574279338254944900878347257495785321304565522704674449460416167883443000160957893852307869394859759573801468120080330869941705690852095675787301229121510601734106334176618267666761281470426065358834052958840675522893793749288259526675060044291122479886208694069131228158520326865805618150418697752442379916496992294757491690231607411856760105178553454150573642280414926164639804205641711867057769239836702763400937382575397830916)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [571203541823821860264330869274094819232439284580926679704741934144733822041663906723134003080809599315481,571203541823821850813671496958380450726876546354826893664867258409786705019785645387562697835244926643812,132938378182530959275584872833445015142,172635677582330275863533317156153059583701114097809462280477783120316748511234134225829439393930209920762317717174528759461686887,8028758316631221398439829035508165547103727210,38133366580812942061508542704889453,1053718575729995875105113833959558941624897860394659439,21294430418506025786934206514259845263562551551954648928956016,43811946043037579180002533047447153,43811946043038317049765481429511794,7780118508980313275455554794015717577218666866115352726106002011894787015053963038583089577877210611489975924,395289707478386692770086446154468945218076195590755451187189516481151802188280015188231914981755167881063446192696951,2824649826625587333360467362006302228728363250896663327898671231442632467812755161844591708919266260715765383825289490040,44217762628805878349397486129557113,303082726124854930800897401726894878331,9119521700718515026009583279847872756352260246184868896120196344155466324488403426875601700755282692140183169,48253138119920250582416317912727919575873270695404357191662123122501465409311399811806575924794530279608417365639,13045727514478734424337981042334009654467327545787353738888,18824324424095979590810715439771273,364891909048585995331683781792820899466,30505942510100884899464909291302539,343615579006593158382684746884321717900,303081428020920063711476432574995508878,4599946617810612230993950142610867977146556799324111690549571036667652667639395425405786460478780181819565461431924305554,2911754666534079754208972746387,4679299416808099544759991676906456732413886175518248965302399038970175822456285503029023702137601151945780885,254547866806944927759509221659836494170112611330103514198498687814212730393889557124701714896238962043393558965405359048868605595,18824136287437137713595854646259357,15578673360393458889242213577305759,571203542291101620429946028935662370997574633652416536652889744630258404607834761601329357551776210988704,14604573000963122890918333606112935,247185130998685664019645833708134998065906515363486967184782919902141186163337288259743400,30506011845625926320801134119923369,1592496034794521374706001814838440868686768037797375658,2572472060365311082754304677552222807058829709667875873596696595794947554622439077656550667829819295523377741826097262252,348932491227475346269392866984326147758,25962752021862662169265993107386031,137394892148245466316869732586806952464659808136881,1287202963437326636231403270948787185835954454936432311,215531302575405601540784089257597281338668368332435128,671103750853148047257074382244636149647773545812934189585143608509619992904308488195451913835508128858321036393950905,6899415040439958928766713236668568573080852589933096433447905790599919114727362608109508922469499408323030714,87498540587371690445617816978294158333599440377737678437867459519139367547506403019097839125150150353,1412935948984829909740118746747553524223932918770446076,25962722369331634527283676212899588,233962301535226727747097546726480326405,69726994851540752119634318597336159363633296322888623602260135485179529378985169690788734720742108936,467937156403020371065737341862803195850916827762556995167239955593549887815015313874169903226598195056917850880061194,4679299418448537588347250195041737743520987033668943524654714127434250129593822738868810041769343106657922827,492563410275735563326268107805171291073213222871343895695779438018670395015053765922665721480323779238733382951218956,6228353280430229548010373537948634637496832002826939568554638815014673,68544546035087536803249569590449947466883889446785451871644326225093867003389745319505958497990481897137461374739,38343818661894483418488538137425537310477878076976055151151279897476816035450525127810697634102619063277457614816976335646484,16950243382032016258489582540312572082906771224,42090562382721712192303946048115271521360614124813502720534072420362385341800966603433272695377812992916373745433,239270126800780247130634770854611955482,3211666673355196745085684786210872366706306844,45367538330288920574716538691132164266329522977007083845027296444710523638372062291149782741616652866712370521249946334768926,38332820824731696212880177018060141497966554595999303292825030681058881848430387774338029894229245124829765545759,16950308711590272831140363584301844052973498145,13738239137268529531071750836051649342720487204,278644593320595867425281739901218278747926050733860478624069801983688388488998,27423036036831769076487460338380584,285804709439495551859429021114890137386,25962752060549764190503218990460716,447606166437974528901801482594923707482724822594568421091072651056,571203542324484567502267599222941318294864401726928378708681610315930148243153146525951234839359385775921,27586176753566502289896292148358964,58752733979435133547250044259420081426494811766180522652755078771607940921,30505942506474107620833176582926138,10544838512208173093143353877486380855474323731895815515964,1484751216127785373920747068845963134423286490103033663,4600154710257228967946885966564353205071828962191326712086416657912795950075761046106759197076896466553321222791713009474,13045727517036719101590237639160722680409099958580824584003,289791501060241607873256039778228809541,58752733979435133547250044259509284407288934258746665525845672217631862600,10073995642926072339891114764280783099917457777223634968415773900308970385413613692659890523284192548741197643,265862394982954168886102676221156929356,875470296023690603337077613609163003635685504832145675377007275856,285804709479109633116561196501484121937,22068687892321207279888501615800147,329669233399453534236691605304192184148,571203542257706451140005952521495764062134888225241400989072012281950312870974443242764999732834443833193,3773387536591478903402006687609,571203542257706451140005952521495764062134888225241400989072012211170249619661428676031992497196272562105,8564466252539221469671730189046967491653054399,2572472058110471594312756854681000292583872108573140220864698777301957745763635851930281996906035591047116302162296156153,2777894360977403990719982699120672364147208071654065339160378782268110081808429659260937860623426272338068942606082683834159287458620898200356383625822170356616032877129727]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 688761509955698407556098692558327783968966036339841509430973251305294096980002505797265689412665690903771007990795811237069693408937825678671861559028288145108129608519232681528179290445301370043506382889807753877523088971199836542579328051104748825385099262908608242740202282609202444040801244468124747988187252068348540625384468236848483629537873620475934948200420452933474986200415670181416146996194413661759194881638989298148194624826257953039923263325150048971576853802594562667000120805249263460006175577739655929971647525506898340030031765588994286952424462318931369772909662625513663918669132934694378856431459310847541522659167131688638061145196084866789408430612986120043585184292482840917318796418799258796752242336917085539553943309104483092816327536630316464672062251027335948386821431642388891016794281697733339018817781489793110973580523635928641156814361553864996612898816455134546424136746198616255768957039680772176124684343613693816710472559041968651524843291880488065476019828387345602377558285422485331671853597961546321840334444211140851037613427703307461821963364212860369865908197268271838445938105901734623519379836246343040707118856028412800703193371673948043376034148250711186594872992249415506512366165508894314315097210098388237097877691598636824628152012559784108535910852854646098309576155311704455079586204083914301466323100252083545972357880453822685414653056056472500794175831196661443432922116171449872235548114251353610122977173284172757265816392155904903837653019832285037835077632235777335958069477532025827900588633760684269857058407453514607891287737782469698688195815520023132136807876294749125625811870747880900272569112768624507930870864383689398536212752170451856733554744821314095151857439635043642816739540670979466707289442799325464925795840805948895457010601997172180599869486446995896151812459667809876408635011513772545701880558775523829359906408136417909420381396157698298246323973477945437297427635985484379753499926577174192957789473458834262840572838774531581689167076464912951839684769030902262440327723720414784494989593758537821686627569769081254797275827658221415361910068522224889336445051236763470770670105312021082672593449847723445437868207882015708000076938755988787452148940167947958626778582951909145108280169441650313810485041852789785837606331352490764341730208327551754483870107433441878859620172601011121763651846536193139952682108648463818762523512201166225154016087824000977102903048463258454071473105174139281103610481968853322728907498558964567802336525278630675638545206838306330638606453982345473185728336803378527286586654989016084601842710148265970245300420741156759463526994302078390925891064540810888605211463567104165363434588221609570043718786560701424576321931366769699792717663263767064701924529068634683528137431925588506406107645440146140711299559871173318236352907087167500430744473332774152906337479549086299088245188063595229344146508343023441951700048975853331516454497813286711447420075654138431195398649451939120093456874993837810225934259349543700868522196841915137522924836104236785386844677617890332560733580572086502170804700657693214974457601)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [69726994904505182023926507876159150886491075222807788206673829615621368361775073791110534208336015414,12775265998220678804257770508992953493184820728499219542073,343615579333458902830439810956124041274,24345959509685808721615296991872476548552807380459391764734372724110967073507170857020,30830530399281401442425111318016061,24502874080243907596768945455214656,75132985254507524869315511278617451687354267601860733264998465,24345959509685808721615296991872476551110613678972649470251030544180612139338557567043,41945241321511058780127383565480004,4679299414620748650766895116004476959715428153154260951389706891369310117551745896059621726881919432074047559,29856974723799896870402433857531976,233962301564917945138836955728106532937,82523071487756025043726655845693228849238213702596900414747290104853605151593417944030584060606719841991601008714,14185327923601956666522034756014992437697643809989473487684305939110864394717074749144779928907853,189560776374935399978628570110131651781938019248928574518667006171407969501727300708355188405358589375729658990514253135112941647,180786690887019920381739585985157640272,5516518345920857878089835917396,80356661767205336419247791762621884832238187176470805066395734,204715715884220399208252957143729352792,14986323062072297947420167895828574480673658005873218276414446542044196791884814955403390711509083,24487568622627189143082147351732081937617268829,2901987844175112253518834066566160379621470,353595011656118440685056017081438384223,690826548499959137620896500222307881749232684763845388268169598416719804985366744664432637359503673468884985458471011,36030122771129214328850794536559819358676959021448863584260682856252441882942344410090303315547066554394671158282255624056946,36031827495235017124487268183635737129640305982424500457759630674002770666602208328971583330770635912128269531363464227958901,568904797281274504812975873158185353893626759234139483209434077955060403056737884379930602307496073708471051452788854,30505962323187766345569868097269905,348932166708926524136348511668171518099,3211693913225001301655899609648774404913606844,3169277632975053031883506987198,25962603507745049926866827702448320,29856905399157844463059628914553143,61873882743110768079272929775055310440910392639517419519947119,8511596051213470717727893589303719475274563456660805598291089075345401985688274993203745766093186,3169263123504034410500541165955,303082807244587406208585174108722180484,1592405421380714755518802917125769275776385130293178757,1039013189845394374722643260413051693440324952292600199784579026068620606887193693864316744070,281812644075321763057163908501019570567,68544546035087536803249569093855248945150451634180537482597508494759131817081673204491903884909956523757523808675,303958742797605380815309990593349019856628484281743332976667077555985576157240039983516843135290875350583755656219137860146672117,5366790925631620877488326231925314094741858245875902729839075770314381360385333463651534206855485841050844884224100643327]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1174294201998670304915610003583365238785861156610421480282402283034735327730684154164984573008025979653767170169351934343402367401278390671482819961224515400860120347378327689337472092618307100689626772925448828872320139279543992645009321563450894484024771584596582700788117501794838498227883028046893533839394264442990629583158533177592327490480385679349604481251004820025109755064622956814564135962542174932354593162564609693035781300822543637169136667816074373419122862503882355317910002545461243521064357023730739807593575254491520375053610287981952528952180130820526194185595386260738204865310123260914071426373034298480294969446906211037862460603411992474208871215396966626804934712291943776635683280328103359163056584820177424851586338246663285373605520872052577743357177716413884772195474018765799883202575654667894652441897977199813148158802256057932772689373126628534680381553326668323940393909502564281129295255809394386688437198199710513177028364895866391634838957653872038665925473655344116465251607843711533497460444953491873481038096739695894173568140557514206098331623121164551584291196224928762129770833299527402811992574864871461918269351492276374035187685940998114250740540306561985247296929375291456484593864181913774170275958013039387260391518969038216012861669814273768577203781235088180364478931139092514562187458479561392362532299603101222049192391993719144038105679512249536929790343664597591438530301464228082611346300654536484065455264641495979430581860639155440020224973529620107904913184997633411942912342656820937797125035959436416659485648146091939907626829720197680535648836275411569883136904338380743221827137962393756459834456789445279460276774346081731706309123839430313014126423224603239340467456586339761915569600150938568998048864492046662375771558852702351356469904225648221683711287566749948900990305891506909980755298052902228077091620491081755186977693851001004410546347364255645921909631858262800486063266543205010924201598316527355160324848892572639924695195435488231731447876963168192636921408503150078239156062321421780991168492337562168157958692849044584753679665047881725447458971908812458732800755668508903279492765637914418530721216685227402176962302534725457159093729776718300028772668551588555266678146746761331315882566897907028126203162766870284288563006412744602652112676238925386051532338529192622701308995123612954455922390669744568845946629758020160638527026892032242522909301907231385697184793902177624486172162688904457318568662570849150485851638644916277661563459075247549741777643120941595868218171403855567178364555689138067346571838001317160356790525636225620112103967137451882931348458752700036171794554402561718112341068055372736633551942019148769812394383001886931293059155899024565257083604889353293291464530202334621889320050144500488055825262013106030311125034939729493927429062357909548649930344939318666777614658458462337089477848219638009350219806420739792438464)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [42090562382721712192303946048115227054482150836239208696762788764277584371160792735883470012534561988582033175452,122767958524497757726124415390565802849922109739593741173779185343676622175430138642784320705997681571,1005715116232685631292411210879515056946538884717696851770224167453095338977022371690396926373218918446053,1005715116232685631292411270168684795272753230580998438944938161831222859358462044379753414427215413752815,8238818232178160691547432639524987346506046543607372609701678206742120998857901535721762962603410967861769215]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2251669866687593212075814259725336999322845165827814737432191812842113732408458332006937433199247755215812798713255429043404806078652513150848536520003395556416335990593883613945138924105685955905037764456764127005852878535753647673532448565427378000742194129708522077749283627343579556149481930318514406605635849243186947338813771527514833689355729815306175520388351878146133716735947358938953800108574619217171215491390278989270238255739958156400786801679926843930842384840406994393263912641808010161941009739510490121544595172084374542398256784135945012739441749190690880152081810058963308268511910594233878542969508781406296345903388783835031984408314406988320839759704968697679772682948161637194088586789604035440572316674273813010966385544777919517836657101125398575539432697948041246859142726336693649578727967300624292184206681838878857960229617430847673013121013735031740161456097864688993198586921528663514483014803633495386758677899420985378722850687566706422325393102040810104337930265578470152952298689437816304851492768906624855712302119662615088698481760720699335996948084234822070290753813911726888951508364279019548240107145355895536534240329191286137751459337754880051258616632273173667603309860322469967726163281823069004697673077366721425175418945422412332797768714501114796222856508782606707367657804371399445310104358733615364949724865070746689392626498194742286778670838569581791777882628215590673477534500455382673805098044833129293381061453518768695443059457570817585465894877615892029456206858832786901812283765681596584872444874240127026721469556641898785877063486761067103598021477251479987623934793927430964503821219657920402615173602340010200593952261930324966598501734471078766074918525343691384094454503170628059327457639931564099773929662420828949803478393366593548820108956183767359646422413414197808808206027638943819535209957142258860019698562877036377238619409957751819272709701763844117602812157409322077240136384578578509323478670631807289490731395633189891005991079476220564250294733837091064471116328027495764371270884954911902695052821709880491123406858114742540236190548168897267190394720526864160135606897101100829970702620955387831549411816044832929090669411783378247486025460812324805154779973587198158801713798588935725178271554349903644365454974747021258425900993909764438365456203199429561987320328170496092353043047143453700011691880259238820231488137530702658660806226056571865527952746996179825357999975438947501414403899083349646142297236246625792203738447045261086864995634628075084723110684563659852364253730350126014849201114996798431695727996115482766632991460856554595869699458446995558733669521753895471036361043072318034260146073773596395363414251940378180324106553750960498505858146291310920496)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2836713455209229205919833761944804426298514,3763488853013401896058120713363,3723874771756197669667310646420,200602340649638467309850074452056441200032125432984,2971918885459693447462804808578183172252345768395897095585527184854512081529222297,69726994851540752119626904283576069941449223836965319461825033473781756414287345835301377371711583386,2971918885459693447462804808578183172742989385352924479776390056821370576117707931,69726994851540753273153258906052301114120672162454454793074616505100916140110552415473962138090976412,1782773906576925186282236261533,60127369418424751382601087378378793757772960367188635944896384509686569018525859503616316484993126844648149595294,40888108580341509579624531982559086496467237015321412773068959496889427553776069084408064722194799223752754312351,7339766774710519918403202527988502112267779412023313651456120440481971037526296743472043526905480288911078560,60127369418424751382597022756114021848402691076587315399994261062573310380845903182968253131869623942217067508897,895967623865973224976250065486283763536292346232128171485292142912411469313336841721673062689124825281698,4991224191936219431106510251777232238338285768471852145150024585180161395193694008880400018227136762042496163,334955385490157646476284166001124036579059605629513013436980916198518190520533559933718587307875109605222536641098916,492563410275735563326268107805171291073217746331207909527936145654009828518617709591751673769042285934933990738867365,492563410275735563326268107805171291073213222871303452484769597416566310182484871361954255798218237112852000838628518,492563410275735563326268107805171291073217746331207912819748729318551407966327055752623265035775118698985113853736103,334955385490157646476284166001124036579059605629513013436980916198518190520533559933718587307875109605226935761351848,492563410275735563326268209659954168662437460190519000775519191735071441649599817582337790834002005632763643067217065,60127369418424751382601099812006109279293976580382470491621600876653200452640953712699766527378845006938280932522,40888108580341509579624531982559086496467237015321412773068959496889382952285672266600224167556397252011511362731,492563410275735563326268209665425149221765288074214694998881303853055664040628015266961239443421429974186861176927404,40888108580341509579624531982559086496467237015321412773069001401795882149426741320748236949316704370046523258029,60127369418424751382572568874892265812128392435558545920700532490091804994618427422453276443766937331043955487918,9119521700718815411413201607125076267062547866447050694021086182579328530325688001372710757932579455359890607,68694852760383694997893023732034267571187510397760365891775444995787034336401944072123574623777418053342554338480,334955385490157646476284166001124036579059605629513013436980916198517825145124227207989036386666930660581605558564017,48253138119920250582285943134090447414315941844574640037498720273578100853061525291532216184296195065340514907314,5890275649404327463673866932706044870101717614185102196247817763977229664222582984839669912694629416090842291,3723869935315049426203943154868,492563410275735563326234810418086188428567002755011840611190591859288894958834387423530176398211085964129060083840181,334955385490157646476284166001124036579059605629513013436980916198518190520533559933718587307875109605222536372663478,63885037550862884547224268766869048523095068658635781682151499833983381564588542594305708978968352263242063656119,334955385490157646476284166001124036579059605629513013436980916198518190520533559933718587301830185359248610534995128,334955385490157646476284166001124036579059605629513013436980916198517825145124227207989036380622006288493695478117561,5659072544369420589982081656429497064837993727496714944452984511390411683757027036117740437151990665109026878157513405626,285804709439495551711819039728194761915,1677031144686099795063595677013812167095484,2069129481395296976457563914099343244440765,69726994912656807556429150295769203893416064663910733669863664166231591066345600171785702344922248382,296348689945574140288227841186072373810432578909484224,4415939601786595675776533492625022485228795073,204452714711857725291517842212113441278498527873925242869886107538678557551914637897353511041883965081644433222713170628612043970,204452714711857725291517842212113441278498527873925242869886107538680767140816236419376235170867461356323635522839395241373578435,204452714711857725291517842212113441278498527873925242869886107538680767140816236419376235160898089079139917839643010456946324676,35535793401932841019400216595935010331383439850111087102448710365924095032676598350976346512039576722690309886699280000988357,38332820804573172913605741628962743272854551591666987403423851571903294557548117503264342273516983631926685447366,30411318518869370923228037889395349040214271072646253389010708218330963749376916986288790450279037001888368768235823916233927,1287211732447286754534100805216910468709013154256139465,1592403594503722544380508974947903811350509427505575115,135891462873198315888786066768286716267868930418137428983080476782367244813708436491143990224102896846,22124517204281469781004442167215627727972873423,21294430418506025786934206514259845258726553107556761010812112,13045140875029374798484305082774357634208591039483286795473,34014232583082358616608751840467900200392389016911309017167114818950378706,171946057998943784555796704611007161692619094818841098669414615243759967373287707044371164014823415704891686275296891388867512702344288646355,1508504949279214819344352681737545671084939646980237175153745295624112462308876125751465484189332415059233562595404596455417128793300,281816538773349146078086672142931604693,233962301564951795799655930492403627222,5890275649404327463657952042735650319130539244225818345655159410219835162620380053643847291046306031440344281,1829385139413144554587072363355246228723515532179038658369079389385876945577858193929411867870,571203542291081248577727403978590455405469513964946040432957176923174997872404486316990766719725618705631,24989711411647998040291584386446573,308702645734013609376096423641897320191256263625245817735116889606551444438092414745480734430194655994648764411899472275675657492,2572472060214912610792084768607829310163156020756584131048184295495191445546542875863941626198171041776211435967746258253,5890275649404494349888238497703608225128368195689484213153796320431557157228156906931447400165656919869076915,2528945550636690743959642716626382103774956465105001601502310574004836138006450754433934969712534855473467080581233309261248789067189,719027789233926692341058658255923927673182606934963298477738932443420509873573822332731951608179491714489,26527443219768939945556393819349820364095961283883032940129025370891207917952609484123049691733508801960197380736782319072713,5890275649404327463657952042735650319130363999635968194532872294402768660091654487095733224803684685545846224,48253138119920250582363354977828919816127211635609248385150943958551892216948217816304340253023361767898846705128,5255677268157788446109699973000732512054212609268676170364794590796745743640102404960622900762327504614028698246229112319]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2485108013935975469570954708378088733364153165948951973850400357340445773902352740137309103687466034638712746763710636533209927406098311201184975323550375084933009989949841869716322992899943514355286441470428849101359370532395942305087132509782598916843420927338049849889728680833969962580156835535521753427317026867633688921441471468452701278503077011354328491632860029131362721577310280265461295326547492083756243557077272112380227845112886140471744985589148577501235397990985255759796176255595537366207807562707126378319072792381301224956363524346615546154725353258653435713677764280373485090696436754352026262788625488264042602501044702085302236949981875993243813297339138129788031828971049017835865872416313006858886364476437104418104246995276559491085664214298798652873669061970366743811018012541308182572777493232094810578207896205114210729052805817498240827487943588653668284248986335767392727543091148849839966409011442447722014598225812190074812099493612737909982847942789607898675846300547760137720083008236731254685274556418030152474687333414969960279210659668547025929194299409882327122813622863178530188292741215951830097445633280965910683360078004415773908925029665225818497064189987243015173433230319380506765582642294185307186114787093431532779755348236092926251490846202332425177998776816994021481074915080764663133556021852817408146351925331735423346078933486166953577984257239533108264874199573201957788517659263923648924176188598243956631603820233324060432844759485294023792803078098058224517555300620089153418417439306005930758265122703670992280789125345780603130172157130845923586340721187024821563603058793235414832943753200459644697117038482490275780201716157648981926625471415397780048346199864837364157321900268779622290476849909369578292086116451836407818175736159592733637056046149759754712641133895339410629888376792665135838685851490780021806264958135164211079770270791184661349687779404581129254456064641395004265181688679695558418163523244306032996838726890975487750916485012218762651579566970429157960298677175270728304505151145290625163625864179149601918502534887298243837092730559799968919033969466619746097843574194256272253083848024469363279796705742028722772207660206378725091923500317626677812826966976874959160504823690071471094614082056251535962472946196756967127667182993415388985179138077025893890829788789591110296960640167803391456835248205122224360223251705867749543814178860302533160076039245069775415847468462127209033671260578264719049350089425755621641949232479900538265356670712443970682119832000914018734677542110931311976691330119427693215957025393820856907128507350174797898764542230106912633867810661497209512322460250871167626755889523105144679764359714047225085622693880507854813525001602461452104587703740336923778818085942348521375375688622551863807828058581272964822072524426364577836166341415997206568828304441512811969375361881900311715974435840040009965268133573895978513842290614849813442971518091252729395596786063735948723764421209730268056288020342609949546397306220372742362818352310202935492909724853979348863602580)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [69726994851540752119626904283576069941449223836965319461200601705229533066758349629930950235611313770,2824649826625587333360467629020984969360390014619586459195229214277114376817335796184032998473476180174023545417355081323,13384332785131615422671942417959593733603864935943043204503305057798206847112022323047275812894336,29089035098831153174748398756677667689725125279253877413430697588748613982717231480910622737097569869545455856755971251615425,1307903929471516116502350267122445419494339623400558978206227434351155332838443997146462140250,492563410275735563326234810418086188428567002755011848838110776698721984380352064425654765335944588009359829513647964,42269215117471162128214846781699933,4679299414620748569276005889038518284125578781581912535509917585150625782868059008411141859559470571865618270,573444380992369418655492769155064001309997655804342464146231876530304090271946496901702977080993303869279,573444380992369418655492709868609023539289774265127897641079902781524834402316063435752407052083622164320,573444380992369418655492709868608802629471974091769529285178885020028078465009820515510794670331102607201,69726994851540752787486043087067430330726799699248350781675173297359442888618498006156392799680968546,571203542291081248576330880962704878861492934276505219881734705491032586332414470649184831861135677437795,281815159004974888111431009471082805093,46030783411750702559212220197982243127796876991298022648526123839095943496385457353599183438671189125562045655947752100706154,344805887039256266279353926026159940030317779650471597643880765556961971168549214092357386342683426958373593601390443,16588313339013466295017830416050624544417594045182791623911190348371768531765794225795105188755309,233962301564937288689874595938543908718,13364630300459275581077350427249839229243026060363548604272,28559851261625537006045940597929842,1053713460474248880069434960260801218163010672790091635,233962301564951795799764034488533235572,81921844586565923737435837676347186236300481666617942261050137744187223176635314048554771399934489010873709999989,233962301564951795799655928293380372342,1365044731868317484069351657248773435774829307583805305,29856905399157844589162622336022394,5376638963953664962981356231212403807655767803966169377688346298648843322214127849313011653906098358646917283430141114237,200727545039833596032168967220389951358,6477411295097785770630322191932984575974459881452898313331977037757855778623022758485844699119023218814465924,69726994851540752119626904283576069920056459339210595013716088712512807842919484265209424667406874572,69726994851540752119626904283576069920056459339210595013716088712512807842919484265317530849941501911,69726994908579253976521364968737935374910212861668312227791226641229368134773257899804964906158110689,69726994851540753940945690608646588357904968830887305845790054933718627129724689606879083030091249641,69726994851540752119626904283576069920056459339210595013716170382275035429925946388748404796510287868,730802463230289423732976366446150032821325400638756423378239391638161720522741087068563193378305296625158840173358417853787084704046701284956001466960689151]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1560958722609667056956731409974809572594027329298836335692906043871227822663133305246770824764719176629389195265105440052633467551475004992273748322504666570252586048129563185823228830502728722392248376358584473928745582442745718341268869311292221638270190705012525900360123919876089799883391512076782639095560102695597176572356547018985212862966293137850171994314493341792267515603106914351482835511804830555353408122192250486541356511918716813497439015406384658926740863757396870322292408694179608510918983799584522815717710189522229274536568316807538239635669148595631128019753138613590553798294311373708695662309961188991184073400044228950789591652840869673097150678827007741389341110396161872786613767274007451727603022806706382527797124319650738622506120434094704126905392834047285715612135375467067147828165846063382739935277015146061238815283704593003249219461950522321221791107625255388837341915232514638420414087912143265279113655784394241517423492911771558479541091729591690797228035717416330318548487188334630165754776242134481672675220530878833836135691538522082793316376432889770366607016841001351173634247368898149309130623325910020961246166131630131644345463921369999050263621432790604429142365907680836045258638275805594115820926332598572081764582285108071815012264776250906535779088067031074139973223421961312624108515523440967918979231235801215823139635985267389251161191080860727339257303832786113968401199221233327482450355824623847311467631396289678029904874601546555209517700986312946302654964450868606652762254182819645733153747896721113796231538541683713453717562308108727400206392412354056866915625375095727725034090561964386973186594280477055421751174681324905540216328999571259138765007579580214908259612483304508747242219126991275067434961644975954654946817470464198039291544402775356222649427322576849256466332698661605123963826585522376269815063525594310445864952641763371799607574597340389423012642347864461156918500232572178540611267341871467413993374010114925295398762938079917606008424572683524480047356728845066114297766646600873984454829921027441502112365767103137635195722129945911440820719533603281563188633897737244541506029727972488188080361581970343638909908740914755723752488730583746219224815480868312829710533433581787076430455134048257511629316116766988554146495240515832491093134853619129614028795100325459905550789003951296381025808292678584264017236676468420101931705020512788575230483689181025289398485991820248607433520787747666057291592372704071048288624775378234845002963199457314679568537348854549988746560024351719744045766413360338548275545644702092577130611559214716429499564929269319151472670399710085709218934219787615821820157478814637575112821689936402331633136481461106017889969206523842769275152644954400089866429430426884938713356571810012695660098023156530985208770856080365049105493100795213930857722764669495507509789266210813388443491668572107772118911654577995737795748038097)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [8511596051213470717727893589303719472663142009180980836635262741247579531366090265418226762627130,895967623865973224976250065486283763468887538832220116641683103089526294138545899161389124502417343363215,571203541823821859767371964816420206500020549687510968621142292596181992430183961983754300003918914107662,4679299414620748524453753650307523909919559802116614031419545173442936758146434351871119113879171165652629777,7798466497908066961330588654942512698349372032474554414773810314279409457789228721116884316174280565603809555,233962301564946962457776901598420678932,4679299414620748524453753650307523909919600245328025802692143236678165013098812921948422437579835057029363989,38332820804573171912325149903319235870061365209727187375654037394867527787304146147505769884927052196583791769878,571203541823821841363983599891055164785102514906813194352362064906651005992135951065891994938187398101271,571203541823821841363983599891055164785102514906813194352362064906651006316654504724318631644952824756504,77713256278235214592931587740215891085716503738080604496018804093800449786764689105894184092006844024102479575321,80569084058888195798045196145911724911005333717553121458798869915183615961304052973146042074042722766989312506138,79967857157698094491705489113133654631997158985032591571897803426471370450874713211619335130456221979013137152283,9853441257835171035721450549817656552826828295981842520771034016071127313388544700685024848471860872768239900,9780049302123488747349904281167989770721338216328457524811431173210745781353713186826784254772336850798491933,9486481479276759593863719206569322642299377897714917540973019801769219653214387131393821879974240762919500062,9559873434988441882235265475218989424404867977368302536932622644629601185249218645252062473673764784889248031,9761701313195568175257017714005573075194965696415111275875410548392686584922183086848698693837019276904610080,38332820804573171912325149903319235870061033898939299935873629127370531821700283557742249631900987606680601737505,21073691100040983117110054163590871028431647503346132444830873809526735803775864771215130169935523382496900766784267713886498,44045426392708423376743270246092011992316049850090859542022932878531128324170437043638195403591390169737696779041968750704931,44045426392708423376743270246092011992316049850090859542022932878531128324170437043638195403591390169737696779057362450364708,69726994851540752119626904283576069920056459339210595013716072376300171619994678848995476087452580133,655096685835862790076051366814790898745320726405386990156986977336092441892400989352782972873038607603149119747635494,21073691100040983117110054163590871028431647503346132444830873809526735803776595522033795621232365948084340692807696485824807,79967857157698094491705489113133654631997158985032591572020403069009846128484539493330548426088018389745019238696,79967857157698094491705489113133654631997158985032591571897824380020567871481836804080197140988601269733065603369,4679299414620748524453753650307523909919600245328025802692143236678165013098326035173164792690618739164559658,4679299414620748524453753650307523909919600245328025802692143236678165013098650553726823219417401895185135915,38332820804573171912325149903319235870061033898939303350592447255087244519307493029250059077108557654670000109868,4679299414620748524453753650307523909919600245328025802692143236678165013098326134216833072859725518612838701,9761701313195568175257017714005573075194965699706522174080715847802128353035958146173331052775684909121517870,4679299414620748524453753650307523909919559802116614031419545173442936758146434431099281628053432368602659119,571203541823821841363983599891055164785102514906813194352362064906651005992135951065891904861796804180272,69726994851540752119626904283576069920056459339210595013716072376300171629895780573535319107813095729,69726994851540752119626904283576069920056459339210595013716072376300171600185219630686192510234114354,571203541823821841363983599891055164785102514906813236257268697930045990984632544384869865054135224744243,571203541823821841363983599891055164785102514906813194352362064906651005343069127142285912475023899212085,9633265390700124170606811743868656206510358057021687532946105573387018903861227937596777654862852238457551158,571203541823821841363983599891055164785102514906813194352362064906651005911006312651285313242398392957239,43962794396609642301874280832587915612337499264720324389841537658486183213822977449376728298948663712179126646212655205955896,79967857157698094491705489113133654631997158985032591571897824381847444918145465451834803181883955044302981282105,21073691100040983117110054163590871028431708226572213602279054301053594166670292289216116649973004549100204360076931079715130,172635677491535733695365563708136415464912056347411523320986672958700665071746498348912372172402437846391428576087918517227206971,8511596051213470717727893589303719472663142009180980836635262741247579531366090157312044228000060,13993059674160443303804916788762484735459363541899489594357420506280649485867911715541751895567877851307755707947656227719805047123589437,38332820804573171912325149903319235870061033898939299333198233892579079778809657735402032083037417100568426559806,9633265390700124170606811743868656206510358057021687532937127203453485834508973150748193349202350930862913855,38332820804573171912325149903319235870061033898939299333198233892578722939659903396383810185373843814632319465792,2572472058110471571912848408641463748587847595623307223651752098295147697630156578037960777601293438762413999057063229761,851172729022417140763947693520292401756145345408506033857009574487620531080694364180854053112322904406338,184143670566310402751996176969915243052360796750517233295134923782240290809188973617379489301124101445999502769906495189485205827,1191613929833443380768678920166695932030635460988172763162904177942823471281304276450682516467105178696004,43962794396609642301874282746565856025718571966575732291491066005408244837306231219027409761669214734302835715349311832308037,9486481479276759593863719206569322642299377897714917540982000364981179131605826594370918863155810598807255366,78915710080615417205611001805772031643732853203121664269820958024774138228230492221408459989712224890774758734151,4679299414620748524453753650307523909919559802116614031419545173442936758146028753196647651885903216591878472,571203541823821841363983599891055164785102514906813236257268697930045990984622640864555582011936031750473,571203541823821841363983599891055164785102514906813236257268697930045990984602833823926925851147051841866,200602162134785855818984475857304608685577465379147,102285097292,898207368608171401039936855123362061439763388609345908388235980029959983908490169604141454037899251136846,44377427071416002399115430432171152311761078353928956869816811741990343431601942675610819245374184860212562212513281770371505,60277676143722276709202310424383987211691691563061317417039273964128544991833357179372941327522868026667748669912,60279914607337024307315896849306117175009196484892764969979598542240005991107783542473904258663893224475498494452,60279914607337023840056504556048933319985549529362303223631504729883048358625606300929809115801896296352583891455]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 404773707670881105201974460708933831429887059303639768786104933560593377729667418297768093076597415971734493057031121903762699155080022448386150714546048202108348232015489012621211026336761165236048509022683305850071462018473698385551817756362233573093915529068156326243637932007228037813857424892830436857852917363700980056481600141803283967976634907254876270304845054431805672468469511989234238282296705736590774765885576768068054912890401211386732121061507935254009770484370544330739772064434519061651582854364636992354030200299663883047783207654752865003866627788039644102245135483015443220415364356920214744558970704123764466418798412194278259820826551407154331933831834398091610572976666372635458199240519014492619252351870780353794966289265678015471889121341967266621258834686617836730734591892986399794996061657293511557893634665914618321600383009368121566566382874249774666029703986705290637779652100554755319110194013098432802799193962677629958645218893884996507460521593996324622975889409918694362993791151238577083718923420117309352245004764509235433327295213620665652028882706914065543198724967809781983819519928816870391847229007048464638489090560110246976276464935540949979882830060892618468416591841102747658851308659029985137712025240701372158255899162670473866722097937733570142925116881381013400928450012144836810759654128795218565589609116738942824760318396247124902074257850186575929632564315153681808387020864426612005954300769029728819975383148084872000192242219856627095256445955923577714559541268451111253981693521326104657305909050217475028333823201148610472041850545808692849987246487725165238707581073765343888933789628278108542256484533060892378306753161287742552564560448299557426109978859272297065522219939532135634304113653925641414899520327879560522967358974906576198541315413808864483478665638445282591148292294196156498934083228102953628053091141165196761437282423350524860196923366223543067947796817054503341281981677543289411801316212029047613458808496179858088234080698600404572911350573919618181013382429643980138637456918315129436458474904589078709220610682799488176925006079910249790179080005700769090616945368987466424781153725681396162548665542419676739064086657430646943198154304717447944593190458092699297963374239826833398175775259438712712768435405380760654668309939404478491578701414429563941076459506749709055559192115934132002282183561098187476192293873885298339915277734811630378955208609224985663923196448387929481789660175158245036726066636673927305855072610159855317290639604688156631201221585591593117477934494222149760779516446805098226381837769983498022498873203085625780020098935010489833403956191331903679143317148644537396923483124263133741539920053230907573246403795811433753592574151969042875209210765712701898180445740250618539183919679111811631547310905294780074670386193035549421246242009685950021738949442462749106513314667967089886454319042591116392610570732434307193736576862217616068861930477994112158858381656655030685979276767036861732066981010927694223602998626477499927528831736111957550437382222253560)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [81921844586565923737435837676832883106655881065046939915802056417867417122957610481021343249239369427842343484072,13384332785131797629381031404456488339944396119024384934749276347764191919088165431653209703824104,561516921119437101492220470016862199358672499787206963057438912206669740076305297587516250460378683766355103232146257,109644454175799686179889402027860074657801285348934675191164500773281898324251884223686125134014430039,109644454175799686179889402027860074657803093276852069487455257711332100706014918021869758057956883372,109644454175802172978507916885176032890596116552922437572860341793758858248702295290609812321058536411,109644454175799686179889402027860074657801285422512420815686829536511112029277186667702100506141899760,109648659416584879222400306720508571966311555511824483049193814643644750654183446355242601811269499897,109644454175806648887635604964955431330829437940483341678217517923215822424494333726082925121438333947,1595540707857363736193113652148567165434498431418743807]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 871661977781023090104443716185758922430612828835168236549839906654951022000925394815370171993204888793126441145268466185813920431409417298326515022243255732247072063261805290423115839393778912835663023777098434303487723070639599479246308572279806718885962232609352038045327281450417235276573147578236378058687518468872769835450897959969643423860899532943870880583181280839327550736498868623791009789886846740408767441901085372185478587640047959632797234002647984638228275565862487950351608424093774009986759938375685046376199055074002934673332770000086688314422038710263540827391086608794338728764428216229096370970249701668834994317034233582764203161805789739093662923583974275583742061986104809951735941882814145206265015431881910673163867219652245421627360924510045483411894128750185026593319640658019415738757011968191408523628231932979196426841073140917055694733937895551791681373652329534973470353720276236020394886807777281338815388457107426981032296832212996779153641508435026283466736271381381247005335758538689775507050466839255949024338963186042896340228669112184750614139687168189753745835117562836586777748448163465756813966192618425656004654349112759809891859550963483534066171979495557527972229174411411911540833183695107463542788490959613604766894489262033642418841307911474989593175895350967230629778872566654231578156035441280607699445107695135479692759057927601538506289763601567534189467157199761084132472239399842316595428971755622408582759120839951603974201073138514952209810842246129157393017064487854668281737111238468302770644859457471456944451958034631980904335687630568485935858429877822678008483120213641026859079995455335052932825753052856978144373767887291641612430349303817906064822359679507074912676156387750216438298837667472675710051592756698287247095554959209872462466170403621689449658582046037704280591391877686888855813715087169790510418644583788067612428129101225814285842951914844275818660841552462229353641702222429416171449062322543230688453750126655072271002266225877192846749720105078096599867664859044141824385987724061330515114620068515551776256140906394294978520949167934155544873839372852310063163520499205838840556653808238404938463874850963633576600694995394981279883600583922723604566697995469646681259358652702684185797993331664617312149198763353669702709547653846023623455241270186449120122329749324223790696127366313672210381458180875294592064476781136222289131310145750364651688844853913730015086420550260878408833051864211759385387959851174533803249826022333897909018932356803227088288831027919951503147485319829386720440710418194077290191105569934950282347799777405223853532253530515434749737814927499162446966443302505319277944749293791973543396059274182201211135714965250293984146786535591529706042838547409430804089751165323978530447349809308128116346241781235993280648602770)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1633829685685033890305301577267945925262574566387108778308009906247856340800577870135805721644,74648442579278458097675569331073489485178726923574339763174415989960255863469122634582996217963330846,5619077076268085409089012181561729744621147175439836720860086371951928303750897377110073085409410851361943743836745645491,74648442579273982188547881251294091044945405536013435657817239860503291687677084199109883417583533534,74648442579271495389929366393978132812149569971240055374356684503841527399974603392343469056600423923,74648442579271495389929366393978132812149570069325757031721513876947832241625399199331057357144833525,4035101621208978479751435767324804032004502071812627170008250958401247980866353143169569736594014496841051558701441334783]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 20358804272661426351488279372137575975881857554226800224152019705416560970593579233809209307867063781058251797208503375825540652679526789281334489954516270410924640530985558813955785504091673451856691299639714421737009060356761591790943786042040840055589490620270871304358546281158570947683405677639067564414831159550363537179134356879199549179113923852152209300549661913553096232799515030050700598243151257658733316533803162396148920312955016262310684827848252110550174006949058492274193010940702504049765346385269185185741995298780152619489930178090520691656822463394134256070596628254758123751059040436787535350815934753489269919074963298861226557202664699350510076119946228419533019044416397997879959185609865028004359397320968335422923873569892590134446866925653350584379754331953825402825088674346245518789900040238257458274769446033788816048562338797323318207038108802006795456944184328342271688429424202755641312633993033234608902028989270843091414765958066080260955600591689781788994226171800474174889785230546328059594027921987026357153089875095816536208438816645989856165748865210540882533697944340434958717376716281464913452643111047311506972452886843674580176513582688347767224362101810528759060974528988173911002581208204213945802391918172367939854648738427196902100795766984617764946747044067379117580243777800077315566623511734558789410154665964142558282509656281970024412034965211368984119272222863958993373767722218829162166497824408997353127251746976037245800314332115151241851394493953614992632615394607486382475001240934545711672451166106285820880637740339754866075865200124174590496287596538088012823681860888084159708251786876415795984769815014245732138137862344016579865049063589413036498212667157479293146583936022672978457532970097765969665472645225601640464655896171399889001216973915859998109367640627814543514677068685626877838190657799767321969926186896586333566860285710539728381290753889896797379138019455557486817206413673743377965593711837769955064769958761121860445007407921687493864186083253688392137699292330733427798267996932983468059562185824995908522644256450042035215650181422484874283745075818960427222411735548859565252089592772242650065829995378692690347932691399782411746852572089733262482161470307623843028128416594222468548607977818402845796681647462473390348878927038241757039192297838808805599319924110805376545327685400651602008232578311744375521074253057882273475833331583569949122094184506559342049106497804258518834320489358135419868195855537141559772284380341875752029250179982711738871647433073180517769102732251859423920274102569935659681181555706468624026386608573893902146286636648354560622571636328581386881408337026178032779238732661642756280485355766041883060306699491344084322165920593327128253761630544506246917322198137)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [4679299414620748524453753650307523909919600245328025802692143236678165013098244905534750186008922950159416874,1677026496120563267219174400007322886520364,2950369682661069277592456057187651829223720694025007135347950068870362313474519712334501035804886319892211106904411026404996613783243,2950369682661069277592456057187651829223720694025007135347950068870362313474519712334501035804886319892181390297953509369134058684108,38332820804573171912325149903319235881821830556716759420422262429555462807269736697324141353326658366198723493619,38332820804573172780106553376118509721005450389826178582478100938306374902576949073345582980840424851140860034804,4679299414620748630384100571765856955487115135647254789735638462017975591883350945622126343048047030614212341,38332820804573172780106553376118509716481990485369135415929863494788038769738719275927612156791602769150959795958,38332820804573172780106553376118509721005450389829470395061765479885822611923109944936849713673188902263974903543,4679299414620748524453753650307523911355203925380463796438264456732844580965300591992558312745641372830252792,38332820804573171912325149903319235881821830556716759420422262429555462807269736697324141353326658370597843746553,38332820804573171912325149903319235881821830556716759420422262429190087397937010967773214100223341637357560512250,571203542291081248575663021823901718771446684814055495836154443817834043145357647984156953078091936284412,4679299414620748626319478306993947585217824534326709887612191348759337911927030297558773219545144599532125949,38332820804573172780208408158996098940719309700917426165524181999919505884684939659462647940560122680793188384510,24957435293889995082006716000185645043392994148320423119354330643604034286561513174966680345537880093926853570065570092662527,24957435293889995082006716000185645043392994148320423119354330643604034286561513174966670376165602910209170373680785665408768,4337686864567135335119092201536043560711153178568740529247462818128360868068611449922112469717678284403635257240048484097,4679299414620748524455245862954117226215143017873511840410470649255075207453152720671124693733110886080560898,4679299414620748630396534199081378476503328329481801514952005428649409706977560029072168728766209320745549571,4679299414620748524453753650307523911355203925380463796438264456688243090568482784152003674343669631587303172,38332820804573171912325149903319235879107953465217161090182317468414339966958721431723190633651871252008375795461,4679299414620748524453753650307523911355203925380463796480169363187440231637536932164785434650787666599198470,69726994851540753273153258906052287634147338268357525296502526894720841272463569322065380481978973960,38332820804573172746809166291015865070261874193757261836924306217372815119254780851848212149640454046210205007625,5003423161261673345657902976411979448969090387468172542010975216101858309519327916437959631437427928704924633411467984650,21073691100040983117110054163590871034897213841913850220264132050594587721647087381188895771082587969617667000789247717392139,38332820804573171912325149903319235881821830556716759420422262429555462807269736697324141353326658366198455058188,571203541823821841363983599891055164960352041672419897031270674217216825151066520039646659503268099637005,38332820804573171912325149903319235881821830556716759420422262429555462807269736697324135308402412392272617389838,308697191981900039787279319313597463433772400396788689071855384817720813412841259293310995643015281940596454895614692682956390159,69726994851540753273153258906052220229339938360302681687462704009545666481521009038127193774497054480,38332820804573171912325149903319235870061365209727187375654037394867527787304146147505769884926962104799766626065,4679299418448537588331831656936262442813819095393753105922239316676224651290910644714555347531430070189145876,8511596051213470895592684730996385200257063147153016461222994703707521906598677552150811011825429,30173966186362995934373682712343033268480027897615810328489809953327679929122796355350,571203541823821850814339356097183279479155217262375074082899468399100720910693938683303598677851906359084,2351428351924378547762207229016606853799681682707010302707234849507399067860082157791521524256028180445911241684317870194666743381806,281815889340080464324028177186423062319,2572472058110471630155507954802633652296034120105021726119861547932064839470898726808486352846358701480511306075646050097,1113269069662378245979127455840095159231457413975245273328323001543290015770172526162933741164380189638450,135891462873195829272359428753271531042038314036250003593787634185959577654802267465078955120665935689,45367538330288920574716538691132164266329401508323749439704639610908596671383877305406761355846106025973427108823405248495445,42725755523928082408902929747801775947342240572275837097532927633628899613338553320133247593661724246937737852411809632468839,1113257313189732534803418008739317703446260013945174579688804642601361686341318641053539129935048745271161,5538029581334353628410560528583163788824350337643101570316977315111999254048620028943472368593815384085469782662313000928,336450965775583679951104619745155921157817308976852689317071493894534977752572706496222281756064591793463252105948815929909559295]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 81240002477245277353457867092220648153642060517055917452606870228636630774203749531881314731251309733086847339659246016546520916616944568425240761713905554823607685613599823287249360140697662594341993626410689307548422337361510914152257610671513791949690864869522564898399405969841758273915506889937748510050319434136280440295757052881247335209103932337863016589339021332357281588575250345475873935172483878386243364037889932465391219717894827017065850728711065388621172443204806868907997191629070978035278147523339834097308354834027781550202834604079386835292286319348737105041883382046856133143642049682258057602653296675207333236044762558013333603843202087051293003315714558791377282233509087064649976175295591437225312772029335953668262977639385146897786524656130454813107260001885695940764647168468416999801968859543683094958412563279301227319498395225780017289013818364538528084602220996711338003538634893524482974842789332384999577532362581372974197636619693861624514330365988795288614729400190288079361853980138796648595441266707689401045158084405644586708755165815653828449180493391300920597848373527554315198884054425391751118319530568444909193206389196060128195347845807701344397919685477391890093199909292833282570008922244126488795606048943066401602475954161751220785701434129112169727495666416398869821009108794823854909994648483994494723553633952873465232445250042945677102640262560786754798612553991496627573156476526709323602278369663787787835729744361845095058033789875099124841848608643400751489697113918189182361328420545507851523719710447676732390018126515168655285866333498753528882489795035416564877501560581717078937985250529988402166006037995144543016607607558931319360551577277508850664207099393447233697316149579944958818234918906594069529492614311059667417943997071823159153504311088450638182356243627647705797093059219969580284067700424851610429559534861051107880509906588025825772879243855961597313371135986568235379710583604911331040731267668287237075403186720159599929782840935024711087672376359274123614961700170754606572088385681204876662046147781120814516221838863513711143492412019800994903584360920009501087626116688534970037707807708535500228263180016246267934241962525984826021457925120276593705791568291628969778643181773407931334081812319561452648917151069514194072373464254677593572258669772920102982723995843140625693154249733502270013780616178527327105303324116562204935636601564442654522853544850904264790972606382955435772992876382135456734755675476018462947060574531070701486612871972323647041618739247468202671747168254887905569552861724262036431196313976121777007901726937408746949340629978164041191918883200292514346436444572013466954446231203529963914659882158930406462267537386525255686939317843750901673656003382076954465442215904414048012258994850515012842213814915237608890681444858066082680141066627601076264570569108078004667333082043953944206443939161679756081232891104)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [249905249039367586058801637076544176195,28559851261624356414425208422187245,314022468031063424305767628007991180343884435920623693172099173822919447621918311218810644232332204668677369339429146,135891462873195829272359428753271531042038314109815776597788869122692963784812650256350471919302197623,69726994851540752119626904283576069920056459339210600129061120352788817258852978468611458253484835239,5013510074848078763779525876860916857003472964551394086872540609433798772696009845657996546259147833904364738354991972863]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 8967337756858529997607497532303741270796773850528626551570629513831028465909478916378677070942747198053093101089797834777680007215685596917474544057852972363612448117042347905950776853663569039801766506480995142449229856724444403036623480208209919714861895016516202890809851250066542329217260159965255700432291650304872486036456252360216606756769262078944057206066003437986592789070480168432153028092771818583327565386186162960743861979084789831227442930196838611319004269748945391937607546829706851918813987673615558820477364949191896500076951998973965134625977544471301304606834636372940270948727017238980089176598235760192436405652179721563189955406814567531248986131650953573967539989098150099156705387053970695184838293018675943409266924883211292521096210402947893856215020682156714814109790049766029590163866929526848243711983662976685137853266977852934502803987760604423510359681511512465437807840002463045614296839631924117815026212619748041248419584475129889068128655723321357733499847942086922708611080157589731611650101041954337223540531912374426462365324807355126152462007537908399659794723618765131537995421608603249731973160412165448133505792194725699211816096637451050073579961163352717046698943947062636456792527314595161049252023616914759971599163462905714945133904782881840428342604375687950124379355230933539345927970167306386770189787131923223898353496569843357243945094128089407122577602625222547056152893463925053862444654393158317039807407768422701536244508197144777701779535735811608672449155429471114854139388745236460429409254364336037150369847105977381285577614324272123456591775284828602341335170358354343377534239506801973853204187157420725339564989100691355571878232140230440483405772171855866644663235380851032790735778633026967279997305836523591392929040565238931083292959871519532646883948557823923768367015874813361864516458751203706411961747825589580088071219861566368260642230070530998818154604553153591323376424624110461575470247900866521883011670524480698158793381945203254922953687427755177293597422864790226549307618295895584673276953048796685052550675685376008067750344990297370146384299903801517033788961954149858518263528890709148989805227702728882902436091369558259802356613595765941562123518773389279694049224341857589757278240766769614265005472700783866785866444477960986167058678675508721131559046229692694212444589025188698755039065028488188864665319937928935354125841746078908683572306238901944183950121034449068956775513909959483521167170968368057078065868302009258030834434536124940141831480022989291887861899090297988325150155050372738199424032625726143848084489958232992846040039155060887488719822611051275792773770922390299788361847698023436916996497390772746097719042150917191243258213554134032389178119560304)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [38332820804573171912325149903319235881821830556716759420422262429190087397936346353775321642286889740424490107434,24957435293889995082006716000185645046377115751285099620550692346784973196682041887746722006942508488028504696235503625814573,233962301564951795799818084281129910830,233962301564951795799764016896077218351,314022468287953199559580554289159577696200479520374802060435950013941568656682402578111833153704469004115752215757365,30506011845625926032568558944961078,116206206350151208569418720813566833732465262736342725884853393009802247183816862760372902682000900668,14185327923602988850189588824012243094102654554509933600496100770477217144562654440408902732464702,4679299418448837994123716116169541402871900122638358128759757975850478120669790282975463566716256286257824319,38483200975584932510501267461050209200090927790317536189314222663297306748396401408071053947172603739083649434176,8511596058176178463948019566811973493420686531689880875598482418958068141619877967820906406462018,69726994908579253976706650405467390525874301944848501757254787257040406892557140181936130680353309251,4679299418448837994123716116058380997093648633483080962552461490514906528151557597942858101186059294222697028,571203542291101620429946036356307958760059870147235281909566664835309949225047196356011000117910747333189,3644641772358009209633389462088,11585384212481979188521294394324400130182869751339822653176400793204858658543293427127343936127388705327954680462896917645408403619693132,38332820804573171912325149903319235881821830556716759420422262429555596633534950099952471219767240930707726516814,29858014607940891868926636300091983,8511596051213470851128522463866966157605804903816859845567320591939246416074014060249390224884369,571203541823821853797610930242107112247841568145051356050937961450141555286148806710599549443880601633427,162272925413387919993621623885606338923803895695416967644806685286517399003200126456591673061983764156639698611374528062675296587766057517721,4679299416261286863557772582928685233623158854002310254929158661366439897514045578655350211663943479974806314,30505942510100885079628685863863083,19262901058964509063268001620104043346326992344735828399777667887164613163909793036628145423010071269126418157118968392111324572856468268,571203541823821850316348260548593145963391919665276483007686429409947865178003921042604961612743047234511,4679299414620748597791525375402550666046245832842925853793203769616705942905586628769342468992955831839474687]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1861254408382601741265056764939689813830190173440252843860796613996813880114840576445888882579212002658595888629815091067238634222853474398072026949937402970659486528463211214012947485001901680380828390230340039913546371193326611670892649166968908422883907470909720246177160699083540053409105256658137062231539965865577127793872552583684147543266465616413799833584390303292981123805379869295675092951838939765026989299142754960552842502047637311089555913957459170999641543764109093106916536373292271976212225897403445427758435381931395315880098164239032547261617793850103833470767281186598158211135445446843383947538794116201317515047591353247156021349850482948054832823620527976133602250042089954722500732068902238463264417935145959874032681537810383744066700418699131689509050589363511190638166725513942246989598090551317800017366015965413571197240608246146970217940001878801260104420608078378087035039237841168171432337745060326485245907126684276594480772308109756950322841052723791377434994144174077417483485740670761983327688562640681013081806836404962565761922435716959532333264870674804490811060026944703257545672885281389797123698532992775353249577171469382427474883351926740222762128191943630412557100619517539170883589575246443525885857721563255723733336516718926430807922700465967853853731277093546044905816200037615011782621302908595461615930286322810254773972783776807052905135365938139615327531371365883593649236759927426218629744529554871253856421399659311732506198967168163638153310061997056100746348693746022262654222739830268392519234387308490620608835922747410408725609869289794900332253220793386322193624787317575518144919277900614381250405002660640990144104979673579355929866494097652050442358539709324999104590733241171149393306249719534384988080232972398896495452424919635295441842320567828171899563950203757984186701136994507972309008125089452285525573395853553513412850578254434626662723804114926717731788198205490250756572742236130931374410935866075995896508284615798228240020958575459683853329102997123227898725682494796222727679894087774485136348337567647008297729995099033947703171399383648123096859941617354974610661050592762089592083047710136509875958730592019590713596605222715585558949707830871012773682439981847156496368725418201368216169335454124899531879490706230900276360838269665023628505315411183139555474066159159654963090228131834638311542792729393502425833633402019894523103508709119076147428210107545183601763122444385576541105856027206346661755108161326844929868345279339640305073596785220148903554211435104341746661405798170608865376073367783983336889104578464696306572772380595647313585801279589019206066264725344193180150887483732617130953127443493075938021901983504316987394955272150981775376637876324762922957993449542698713065808451183660121657884626104094436641962384569019508322891627771688454482491596356478661382218233421821)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [80118163882995619818290415871328172201749202668162724043255244170942429495303438008362560392490060848447017305119,314022468031063424305767628007991180247539989700110764823142036395735708771671930116567177176766679589738425377473590,69726994908579253976602890741634180966045395723279055924081893743955848546285390235105939045962859614,1305153123558599692064260925842848833395939838993941622,1039013189845394391006899714827510517285864856422956524117104564445708788073090767088242509021,3723874771756197647669024048351,646494481713805828517384779143750396762782134401025425262235642761746633330789278446737286970975342552858941232104675,38332820804573171912325149903319235881821830556716759420422262429555462807269736697324137726549325636294905283814,1019153584685740220415575805706830229600845758575533957971200201309341660409706558078257910500738297251049,233962301564917944548577176365174408427,30505942510102213371373151262131436,69726994851540752119626904283576069920056459339210595013716072376300171619992260259252276908620105121,8511596051213470717727893589384604253396944160954086448547758296497040044457519727510543784854946,8511596051213470717727893589303719475475577849724765467727798766759055551146808190986014613947811,69726994851540753758820481962484487959208227354885420546610512344176349759253753086569074773729592741,8511596051213470717734226411084375964098536877167629250040090913610915993089725103393161965847976,8511596058176542736618199415612310667719017974521703243151026201290898440873400176520125164406185,172635677632756224154720546894927881240576150012682365112518182431495629408874666179335492392276355263271997050928014270344054187,2902094853357657266989951594485163613308334,69726994851540754244732294097849660062747384132533180354436160459004544619996153127945905677254378927,38332820804573172947021284261391414962534651325552220260727287130928503526634743187371763486045829763501939344817,148890736912881508309737664857689310643,1039013190695334285147806480061083069069835735286300066527593532789278050588287912670123902388,4679299414620748524453753650307523911355203925380463796438264456732844580965544030435075848794758101074036150,18824324462786328761422470980060602,689911107585615237603811901197840440869364708362369813968012971521612196947235631516609687929476572366267,10000225169258535612479960653910264051105332906873382983193694141876980671212989943064857666574961316007626173,536890667246717428921452093590432880593377391473671898465025869212805622295379844130428910473538086101952537257166270,379282642461101435590098114634279413678098333531258376710428538801786378405061089525108286452647551663072846928790975,536890667246679352440248926353425026051564836007078807821651127401643353289063797520909991955585807700044621327484352,1166976737669487534452547106958919072109275199273350164901710650026905847359376899757624625551639719298497,3723869935315049448196860069315,6972925703717403010534499333619542140462426931779936985976238084707767161487791819151247899174266874529695172,31072737647332144501893215534648009542250074625256776635558921852320889940660346328698939806669795161640545732588041480029637,1708137167255913489233998631440732999934004338610777538373708557895587095442860316838592760645878747910518708922449762187609850889670,1414231471250241600161290819619677750266463592692849444966012338021389626931277048538027611159084913206374207052261766033722298189256,30506011845625926014483791153513930,571203541823821841363983599891055164785102514906813236257268697930045990984523599615602971819690223060427,21073691096346143764696663039992170770337317741628084150490665268089353719794756660193113674574886077534881266555280415802829,8511596051213470917824765864561094721582692268821094769050831759510510202174533681670131902694863,571203541823821851809350079326811440512894090861640062687066346258167095812746814916766338525571426928080,8511596054197835428534142170302320216175274783786388886344803703047108387452515518902032834610641,8511596054197714011728378062235387749806098313854723735917362944327030149176906837384207509079506,8367254154673771582427925914777234879617659409508953299688510295658825867665018942130020547936250373660067284,571203541923958476778699462994281152803764705913252947168552753886922924550941917382169426319240305329621,69726994880060750308105371874789193155050375274468636466055426615360061746110154456788644575952782806,4679299414620748630384100571765852432027183707137884706206737147095857593209222279439145211988201595344111063,949721497678240526029143013004107441353918290654534578384629983797040456926306755754692015019141189715416,8511596051213470947481111088676955610510470025988188412971969345079696756297859796297610608887257,8511596051213470828896441330302256636280224839965752205846513031797528716674409658723165081290202,68544546035087536803249568098905211879085763591375353940164852438720958330343683748470414311272030751212129338843,8511596051213470717727893589371124280063050064024589876458147916422172397474426318928887672849884,8511596051213470917824765864561094721583035565781911687818666057638694758341088974711907896378845,1039013190695334285147806480061083069069835735286300066527593532789278050588287912670123902430,68544546035087536803249569093551669877271625525666836016720451527581054706481081427406171047020271763398286493151,84326752191327696094666868259277320301869334156832404399512104011771602038601028452875040126073634987565958415840,1021393329427930260768316980578112519522548228615318201981956888588269042632295721393511841704117520156130,85508105368150104151647735890960347227563756078563,69726994908581740775139889777930467856435435045443353979478772900081906263473949243844079570267522532,571203541823821860263662973084538195188798281461060101880148784499270333524025662844842896612650859480549,38332820815772717244140431724179103080684528359854499303022765984365830351185205659094278571939931289869782992358,69446386386874329200802716901661950914600196030170991425218807570347105803243237103020056614334432768986527679976,7780118508980313275455554429765304807912470016898671153233842863484671844090188075828040253202329184287966697,38332820815772717244120062856385408160012032042911031822128966277244667081065851976848323246605577317089458374122,8367254154673604696214052704895897759928715088817691194039411665801213860156132924767784695199479310032422380,4679299414620748524454748539717707439572920235758697142970883525566560308665186170155801373449185003527325166,571203541823821856781975359395857321732054238073411922085851124881370702824370313548954829831488606946800,561516921119425901947990177868654008643979182002703711453371704629452362550172724948455297662833859964886933619983858,69726994851540754366134250430144832942814614670953930892159403661466814298806851049067807915326424564,685912119809631256105428985920244800195815197551236068450817745993229767650630899101460535133327542564585042620827125,8511596051213470717727893589303719472663142009180980836635262741247381454914142380742180190930422,37684769993834808015027960195835704142167087393212825679672078778535109702607876472456909659242663375140427569459410111677944,951961242420418330239032596145872394271621039493875163179450708881127416131357106974562651087782872729081,68544546035087536803249569093855108133827865882697348243459596957167878378712797580387079945974285023431679395322,571203542291081248575663021823902381460420676438027638387758037067568369535600114691021636884024189371899,523346227616679949755325141769216398497942771346559801782001412442421064429993436753346548450180243155380228310812157,8511596051213470717727893589384604253396944160954086448547758296497040044457519727510543784855038,4679299416808099544759991676721181247561005273285354232851903759219204491132948092100447252640469531930772991]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 215229549363944816578628049777288819327327095812482881857363665824653553633370051618618994214008202263932435863507362696309314476688919067752293273382605357211237655623605863110694120818659271236980358282888142011928073566922763222236648835064412083803567089939384333971480307294952390553784165124163464571814132324747968643117149068495797105671771404829714766803928269266318233605765622773697147763856398260293204007993371756787449943187868304942122045156044823609262250688312156445943507891718491118619931787210374914727992281973178906378664714621128989038467661397111034748399346114915868911233048610667103646560489771578381014099961324971506639284926154204753758279916920324514707068991501011006111622350378087847160851170533112078102181077413010326019560544564844406444814585022025228715321849572132714994623165949532865331276989281301188550741607808678085262054146514646458470813033502541599126483204490858958606467729365651761364799476616428284723010285719723504310100950982671422392175160181636978511955697717588750612148573196658425643786751727198502362376019637452283051812390066975597810157983050097977435129362925207035683824195332200666990168701088182838472917121559173183715388718091817683057472570111008256034335491313778001680317978468395053903047175829776898395719377434632598561845960964763793679170077808254506643084518066879641112027552361368338829151697479198198121038432789321621043842093625017442497167271559174779105189241926203272310697898893359356290437052044917627040743356843063643775546476950361713288675390597905335965194561306441887573074767628938149288030840988141443630278652467271804305231007547528464332405130439180170328473460043039884400502572432216634058404638157146132309321442589866881134247935740093485732484533697373213398923708709758740968427588138292800318478795407634249752720206729005413710805043679669080863616690301462729124274353763978973486032007950586974923666867776755089306658843874558627051078656155510645268540127769222651580736529072583735298264455577139976690673448070740790005112755982099419613359623171093944165036478292993499857121813196429833714684535064828343756196277168909895391066635912449496226640477170455783152187119530301766083377964516437521715337345586899451089513010168964235828803199636857674779482548899226049252044739907079710362064104012919693240832060727290182379163913285190337839754354964851798358215792210657971614908724560333268592283841192972491569485391285381199483821949475024540366728953756631619448770993213567073338840987170434549070699162790493089861211946053882127862282298732352957203423127744614291887137366777927510127189346783418625701998109209193008526108291824815977311204241541338164659437399881186939887312612573722817956966960428664896042034905333765558644831851822200552068771018701309367208342596382317721538766081740746553287444817353443405155962180577108375323134465697452114742402870149792602053145857926978006760174335408659901230840628630543574078646600741653180250588312867823391312906686822316135903346827828197332748971820636858263910525730364258615245859755974830627956107736972238)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [571203541990708071650863623009058412167808262817990536619843932640381400044433594817213222691736679204353,94907467385465512483886288217101625091474630444660486271865774440318052205260089807027122671484191137205512505539360527517456173130770925058,38332820815772717244140431724179103080684528359854501110828065775729890335892558893865099092564845729199681553926,1552867664385147857097607308683835010339869674266804693612456619635475628723655207120927444741562859953871396945893565610642301371913,19472351305841443389092801355335317,8511596051213470791842972774361074100737803876329467943460922741421761083411237574102422848128669,571203541823821841363983599891055164973832015005995216928238806351393914758433212292428300896509490218727,571203541823821841364105046352259208932249466234941037644689219099060301262322836785594613588003806889872,44998532081023209254546091887792710554608845996119992538974111,4599946617810428735424270023608170899500933002122970977445147490379045291951026230815841817050423800564786441025013008352,23498713158813017461463284809674793785688059495092222961188684580738115536855070349165094353257313807473457984156043624521494435749282246754386687726627197103500089649371662306,4679299414620748524453753650307523911465631866929112817055180214157886684268518023925205069472624886484682750,68544546035086169671377362662783601128831401427960422106151532684458165845142899503830753836701479288887826302975]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 33149989571707313812972738747824112631474681859836919902965879048523680442902526901824298834743538498920148342912705316024851292581998973518197845578436918548860702003186989801338997556622755472406723422975817908546624826406801155497044394944658762053656442458766215716343012493011922933504280983680795305029243328689727252732776635606722152156321924885088753833695952632030644811668388050822630370841858135237048269754771057139451889352988077104451597953261402583892809527111020262876765933776354521178018032339485556700347832290396172737203944610236492343502647151531099950260924564860040834585158092045604160373081634217466002721575112934663911890742721920331914333623264034273584638635028634115666239722122304181035263440214968574169410707317421723348933751257176246314737425692970919957620133226420675262269438193780734475804675930982551991526698600667783213397823134444312749420795060153831034591669276437454134417715426370260059046465587559213349384572675021505282308118701445918074759807784921922157872056591585659900410610742227350260288108157591219654256004238453438349591868049546312581789149431529855451271713505063466882954762378452832607920854676453613343012043612487436060877395243555598144396162195627406414796521736888440467558624911176935925065914902208347690899358988042253596747241532196243035924432089299771140330164742499270625849374796884713336606230687232433340921220468347629359982592326739569685277336231501395044162833326203013107810900517838609942495148860003239203158485152082916643629358235592784812194372826107898786195859405537871864726716447122872646570841324895015038768832298636319866014737258645631741864470275817025972136927454842436447108756566462157840330675025571193698454332590650585970774368051611840849704095813916748082800452945752194666073995647596534845858415132006887003326029652388355806128646334774142344915281921448906580095851582009834442940443258981345261761262747447721512112908672514805886443461623052369039009586797412002625790424850217660372992521166218373765940269339128147810069063359824914529710702610151883655639672490845519051378818645678398336461441666637458906320777127445496593629810991356614946896120003072360280030065933931003655233969899207495914413765357521205280368200820257208649394567164933745881874919950194136002900483471805165896634662238472561307000356844406700944060430943806654221111205891153533617900671167333431162486968724322552671641039546933795904404686701749544558923616495694927396729457965244391481947848962748880820861635361933353042007420649188900726295224800819847865396253714619211138006519410781007681049446207256900134656592418694057409450397352497903994832979412258019391908566713790229792265757776845804057923212528292944392954110447049590021610364954395565409984615274118653471226245778054888761830367761270)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1039013189845394374722643260413051693783621913109518967618876261827154212768988081961253849333,571203542257706451139398801786478952432365211972119555608243029098192246001617418275873806769383314409817,1039013189845394374722643260413051693440324952292600270564641222656713239995469413044426230107,43962794396609642301874280832587915612337499264720324389801094446270991952963127164389913413015457099519684994060544353880451,8511596051213470717727893589303719472663142009180980836635262741247480496162947326890049882147304,360153210208931348548459310458722562705576045937032468107873305338757788795400005219763953148149080540961863452298733440928434671,69726994851540752787486043087067430322498674114716294218713225278919642952489297348667217296123611633,41394840243602919905862835269075273804049043262639945423270807285476264891286998787460902641855597125511050439278788872697306010804499082122419068210352004593207807]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 501075987288563380995572053972395918409285841180268461756467944340237101888433314826878302829945911032948850758350123211370584574780423222228032846918250868129330823184297722713883867919087898489151348034810453626907588028133269253012488922530706313421951240638157853938890496558641446805467108168187231477306998196077824336570696353556724341832593398047303211692836541392639528993271911101925429670173119185849463391088079691404369162278625559311209393165535749598358516446137300697456518644108422658972043324018890564757921532200926041957720479557710498699055032808059213336956904088238364876749459735386789877853096524060281281819873374985603883131031003202883354300158649711036910796497992011558417797053074655549225863224501968894933426185247458506786738913162523089967427970261038483929939723278586973312698650529208694283405986709104463276917375562218681036056301126986082529848731527228772791043566504986719989618144887130108571431537345929578810536515371817730922478463543393194344265013254655858022308197384338006241397723920541845785926358081524873570070830170204614184743211561822014143612549138717765821042446081957620122046890872503694691768602358563174309866419398960002216678840501059844069567179621713179328378571205046830247108716284549596560525859386292898794756036998504428612447293290159312022732040875667080404969578690088759112416910091316710684651885645969253245074012742914182863951372479189033209529111417934948950636758275221934918675908593021874020379950088526680690243379379963959054370586259269760690824619150750829583399715505146245036577752151397550460325333479068796320424074028908317914735881874309088232047110578304327681112698211471649608496597306219887189890203334573107157096031750468498012328950543984137102781317033283772751170106929563268396964147538709138865037768321190727438057361445842981167754406510713194001747636243729449669409586454431171466248346573793548070944099501416168571238874936019184363390966915573108071761856249151757342647915910026384421647045772746444751478641590912172847793463824502839988689969876593710999591018719253183722822908648065878439589038236957617198216628593436146472667672522401394542293016099155346489262436239603073188175629272611845010620770372901009814792204853136870699717734355387381398572079355503527834556950080505559744159865339024077451126584892483949061492784095089045592852858565043339035426948587013847430901634430677206741783720261259638684010202455267225151525775602402862136398839351698826103227964448213485262707587180311306597520022630992358878451012539449532863558044141102588280416868233681704566448391718406568114856805281431495978606416368975182083225535351994201722081264268229594209023378334395416062343778378379078485380698285178475142688018724454798500269205351395054559441715852071611364377266573413596)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [126832664776049118008135163624640099296914667027905297825265865642538390381831776721029793]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 162 s29 18944 (Replay.Compact.unpack 162 18944 8398901042648232107414952263764975997730248493311147693277056228383741503666927352687894457146820951627237637602149511858135210963018586626007918270532956836681382336392646984004268824229744809489157154856754086758698721309464374041812278757880131475185183433187635762092638134060786358293544423491643849891237129906464644796025679481626524587054805645973481589445618325050491580830484526352013280146178700925648792972730753808935292182578128825935352502853569380668336389539006015223178578888538100503630294570772959559839143398191548438346487113337162960497497758379168478672056296145547070963957198625356519553799094148568492720295161415358154144804955673903322309533966232104477556350502054532339837780145443972045037495629240291191291534647793062322290858326289943380679237013298449248044414570787772662927480012582231538395767333926886493005504354764392568536)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547649963748823133986640993682633554289917038088822780884077761056210952 := by
  have h := step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))))))) 19105
  rw [show get s30 19105 = 61514547649963748823133986640993682633554289917038088822780884077761056210952 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547649963748823133986640993682633554289917038088822780884077761056210952)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547649963748823133986640993682633554289917038088822780884077761056210952 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547649963748823133986640993682633554289917038088822780884077761056210952 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=72 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=182 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b48,b49,b60,b61,b62,b65,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = true := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact eq.mpr (j2.mpr trivial)
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b38 b48 b49 b60 b61 b62 b65 b76 b77 b84 b86 b91 b112 b113 b125 b127

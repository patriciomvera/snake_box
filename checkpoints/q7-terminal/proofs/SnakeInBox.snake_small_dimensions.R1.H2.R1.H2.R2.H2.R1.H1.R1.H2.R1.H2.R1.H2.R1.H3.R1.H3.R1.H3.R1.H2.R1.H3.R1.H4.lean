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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 11545476112387) (.fork (leaf 37934023614467) (leaf 37934560485379)))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4374789)) (.fork (leaf 8246941245443) (.fork (leaf 39033266823171) (leaf 12645390409731)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 13745036271623) (leaf 40133315338247)))) (.fork (.fork (leaf 40133852209159) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 653673445696395303623195672580) (leaf 4227337)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 44535522664463) (leaf 61028197326863)))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4342031) (.fork (leaf 4374799) (leaf 9346855575561))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18143082831885) (leaf 44531361898509)) (.fork (leaf 79715733987341) (.fork (leaf 79715733987337) (leaf 79716807745551)))) (.fork (.fork (leaf 79720028971023) (.fork (leaf 79716807745545) (leaf 79720029102097))) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 53331750035473) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908)))) (.fork (.fork (leaf 31339638366229) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4325653) (.fork (leaf 4342037) (leaf 17044108140551))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)))) (.fork (.fork (leaf 31339772583959) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4325655) (leaf 4342039))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374807) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))) (.fork (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232))) (.fork (leaf 35737953378329) (.fork (leaf 53332286906393) (leaf 4227353))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4374809)))) (.fork (.fork (leaf 85214231765019) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 18144022454287)))) (.fork (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 52231030431771) (leaf 35736342749209)) (.fork (leaf 53328528793625) (.fork (leaf 53328528793617) (leaf 53330676293663)))) (.fork (.fork (leaf 35736342732825) (leaf 53328528777241)) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 70925010083873) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 2, 50] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30239724199943) (leaf 727958917284696616160911966214)) (.fork (leaf 34638307647527) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4210987) (leaf 95111044505643))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781)))) (.fork (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 757673105447744466510940487698) (leaf 4210995)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276531) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 66528305684533)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4374837))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65425170161715) (leaf 65425170161687)) (.fork (leaf 100613300412471) (.fork (leaf 35738356228151) (leaf 66528439902263)))) (.fork (.fork (leaf 31339772813337) (.fork (leaf 66524279136309) (leaf 66524816023607))) (.fork (leaf 66524279136281) (.fork (leaf 35737953542169) (leaf 66524816023605))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 59, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 70926620696633) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244535)))) (.fork (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34638576148527) (leaf 787387293610796814962434359326)) (.fork (leaf 787387293610801321311109300254) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4358463) (leaf 35738356228129)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (.fork (leaf 4227397) (leaf 4243781))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4342087))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391239) (leaf 48933166964745)) (.fork (leaf 57729796874249) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4391241) (.fork (leaf 817101480593356629586108497930) (leaf 4292939))) (.fork (leaf 4309323) (.fork (leaf 4342091) (leaf 61029271330887))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 52232104501263) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 53332689952847) (leaf 62129856716879)) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 44535523123217))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62127843385361)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 836910939368709853920291733522) (leaf 4211027))) (.fork (leaf 4342099) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243797) (leaf 4342101)) (.fork (leaf 65427317907539) (.fork (leaf 65427317907527) (leaf 52232641372183)))) (.fork (.fork (leaf 118203876040775) (leaf 65427317907479)) (.fork (leaf 118205486719063) (.fork (leaf 65426780905495) (leaf 53332287348809))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 52233044189211)))) (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 68725987057755))))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057693)) (.fork (leaf 68725718556701) (.fork (leaf 70926889394269) (leaf 53332690034775)))) (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 866625127531762202371785605150) (.fork (leaf 70927023611999) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (leaf 4325727)) (.fork (leaf 53332690051105) (.fork (leaf 53332555735073) (leaf 871577492225609515379708264480))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)))) (.fork (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391265) (leaf 124801482793059)) (.fork (leaf 124802288099427) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 57731139264581))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64328745918563) (leaf 64328209031237)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 66527500755017))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (.fork (leaf 61030211084387) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 62129722712109))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 55, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68726792478765) (leaf 62129722662957)) (.fork (leaf 68727060930605) (.fork (leaf 68726792429613) (leaf 62129856929871)))) (.fork (.fork (leaf 62129856929839) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 62129856700463) (.fork (leaf 61030076637231) (leaf 906244044492244896076461097006))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 906244044492249402425136169038) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 911196409186092209084383756336)))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))) (.fork (.fork (leaf 4391281) (.fork (leaf 65428794531939) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 65428660183123) (leaf 65428660183091))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159669) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727329169461) (leaf 70926889590901)) (.fork (leaf 66528440377399) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 926053502972486242928262037558) (.fork (leaf 4211063) (leaf 4260215))) (.fork (leaf 4276599) (.fork (leaf 4325751) (leaf 4358519))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528440393833) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827377979507)))) (.fork (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451))) (.fork (leaf 137997233135739) (.fork (leaf 68727732068411) (leaf 137997098901619))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 68727732084829)))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 4391293) (.fork (leaf 69827243729007) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243532351) (leaf 69826975227999))) (.fork (leaf 4235779) (.fork (leaf 70927023841377) (leaf 70927023841345))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70926889590897)))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))))) (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 80823031193603)))) (.fork (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 4596271)))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 108311895646339))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989)))) (.fork (.fork (leaf 4538757) (.fork (leaf 4571525) (leaf 78624276406403))) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943)))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128106594902153) (leaf 4456841)) (.fork (leaf 4473225) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109))) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 112711552835717))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 114912857825423)) (.fork (leaf 131405532487823) (.fork (leaf 4407695) (leaf 4456847))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489615) (leaf 4571535)) (.fork (leaf 88520417992841) (.fork (leaf 114908697059465) (leaf 114909770817679)))) (.fork (.fork (leaf 88520417976457) (.fork (leaf 114909770817677) (leaf 114909770817673))) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 99516339626117) (leaf 117110136348821)))) (.fork (.fork (leaf 117110136283269) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493))) (.fork (leaf 4473237) (.fork (leaf 4522389) (leaf 87421711769627))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 86322065858587) (leaf 120407060602907)) (.fork (leaf 87421577486363) (.fork (leaf 102815008776219) (leaf 120407194820635)))) (.fork (.fork (leaf 102814740209691) (leaf 120409073868827)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 88521223397525)))) (.fork (.fork (leaf 103914654638235) (.fork (leaf 121506840682651) (leaf 121506572230805))) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 87421577519247))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105014032031887) (leaf 106113677910161)) (.fork (leaf 106113677893777) (.fork (leaf 1030033819615609697566438064160) (leaf 1030033819615609698665949691936)))) (.fork (.fork (leaf 1030033819615609698666218192928) (leaf 1030033818471898054197563752480)) (.fork (leaf 4424097) (.fork (leaf 4456865) (leaf 4489633))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522401) (leaf 4538785)) (.fork (leaf 4571553) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 100617059377319))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 101717107876007)))) (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 128104447385737) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4555179) (.fork (leaf 97318390292525) (leaf 95119232770093))))) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4506029)) (.fork (leaf 4555181) (.fork (leaf 96218744414351) (leaf 96218744217647))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105015105871919) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782))) (.fork (leaf 140203773124783) (.fork (leaf 4407727) (leaf 4489647))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [87, 95, 119, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766697)))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))) (.fork (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4424117) (leaf 4440501))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 4555189) (.fork (leaf 100617327796375) (leaf 1084509830362486425114991837238)))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 4407735) (leaf 4522423))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 106115288719529) (.fork (leaf 136901614297257) (leaf 106115288703145)))) (.fork (.fork (leaf 136901614280873) (.fork (leaf 105016045559963) (leaf 105015911211163))) (.fork (leaf 102816351084699) (.fork (leaf 138001260109979) (leaf 138001260044443))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 95, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115557187757) (leaf 103916399665325)) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 103915996946589)))) (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (.fork (leaf 140200686117047) (leaf 140200686117039))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140200686117023) (leaf 140200551866551)) (.fork (leaf 140200551866543) (.fork (leaf 140200551833775) (leaf 140200551833759)))) (.fork (.fork (leaf 141304358510783) (.fork (leaf 106115691389089) (leaf 106115557171361))) (.fork (leaf 141300197728417) (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 117111478853765) (leaf 125908377247941))) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4473285) (.fork (leaf 4587973) (leaf 1124119076506712518494186946630)))) (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 114912455614601) (.fork (leaf 128106595147913) (leaf 114912455598217))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311039013001) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 1134023805746833191920087416906)))) (.fork (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4440523))) (.fork (leaf 4489675) (.fork (leaf 4538827) (leaf 4587979))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112713566560397) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 70] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506061) (leaf 4538829)) (.fork (leaf 4587981) (.fork (leaf 131405666967751) (leaf 131405532717255)))) (.fork (.fork (leaf 113813078204559) (.fork (leaf 131405532717199) (leaf 1143928535577245169356555534414))) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 4587983) (leaf 114912858317001)))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132505178595473))))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132505178579089) (.fork (leaf 1148880900271092483463989821520) (leaf 4456913)))) (.fork (.fork (leaf 119311441764563) (leaf 121510330671189)) (.fork (leaf 1158785629363639204299945443412) (.fork (leaf 1158778375661147563935220793428) (leaf 4473301)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112, 120, 72, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 1 (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 4407767) (leaf 122610379350171)))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 120410684874907) (.fork (leaf 138003407790235) (leaf 121510733455565))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 121510330736797) (leaf 1178595087991454503742496538716)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 140202699612367)))) (.fork (.fork (leaf 140202699579599) (.fork (leaf 140202699514015) (leaf 4563499))) (.fork (leaf 129207986053219) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (leaf 134705544192197)) (.fork (leaf 131407277777123) (.fork (leaf 128108608643271) (leaf 128108608643239))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127008828350631) (leaf 132506789404841)) (.fork (leaf 128108608430249) (.fork (leaf 132506789388457) (leaf 128108474212521)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (leaf 1208304440598833875863278780520) (.fork (leaf 4424169) (leaf 4473321))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588009) (leaf 131407411962059)) (.fork (leaf 131407411962027) (.fork (leaf 138004481728715) (leaf 129207851638955)))) (.fork (.fork (leaf 132507057873069) (leaf 130307900154029)) (.fork (leaf 132507057823917) (.fork (leaf 132507057627309) (leaf 130307497500845))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140203907735787) (leaf 140203907735783)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 140203773485263) (.fork (leaf 140203773485231) (leaf 140203773452495))) (.fork (leaf 140203773452463) (.fork (leaf 140203773255855) (leaf 1223157303181730225354450518126))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 103] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 103, 87, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304358904047) (leaf 4407791)) (.fork (leaf 141303419363561) (.fork (leaf 132507192074449) (leaf 141303419347177)))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017))) (.fork (leaf 138005152948451) (.fork (leaf 134706483716275) (leaf 134706483601589))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134705544077493) (leaf 1238016210762704572061983604852)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4522485)))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 4497955))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578857083) (leaf 140204578791643)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331)))) (.fork (.fork (leaf 4465183) (.fork (leaf 141304358985919) (leaf 141304358756543))) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 111, 95] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304359002353) (leaf 141304358969585)) (.fork (leaf 141304358904001) (.fork (leaf 141303956250817) (leaf 1267728283010415679234809266304)))) (.fork (.fork (leaf 4424193) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1318945)))) (.fork (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1400875))) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (.fork (leaf 1908841) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157))) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 118207231483921) (.fork (leaf 137998441078801) (leaf 100617058443311)))) (.fork (.fork (leaf 138000454344751) (leaf 99517815234611)) (.fork (leaf 138000722780211) (.fork (leaf 138000856997941) (leaf 138000991215671))))) (.fork (.fork (.fork (leaf 138003004481621) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12886040640)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 62 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 42 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 26 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 24 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩,⟨(jointC h 4 0 25 0 (by decide)),⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825064971) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 95667175669776))))) :=
  ⟨⟨⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩,⟨(jointC h 4 0 38 0 (by decide)),⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩,⟨(jointC h 7 0 16 0 (by decide)),⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 98965710602256) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 112159850332176)))) (.fork (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976))) (.fork (leaf 131951059927056) (.fork (leaf 10201751576) (leaf 11678146606))))) :=
  ⟨⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 38 0 (by decide)),⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩,⟨(jointC h 7 0 55 0 (by decide)),⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080799796) (leaf 12886106176)) (.fork (leaf 13691412556) (.fork (leaf 13825630286) (leaf 14228283476)))) (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 95667712540696))))) :=
  ⟨⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 37 0 (by decide)),⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩,⟨(jointC h 11 0 16 0 (by decide)),⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 98966247473176) (leaf 105563317338136)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 112160387203096)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (leaf 131951596797976) (.fork (leaf 11677319203) (leaf 11678277678))))) :=
  ⟨⟨⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩,⟨(jointC h 11 0 32 0 (by decide)),⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 38 0 (by decide)),⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩⟩,⟨(jointC h 11 0 55 0 (by decide)),⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 16107044899) (leaf 16107462768))))) :=
  ⟨⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 1 38 0 (by decide)),⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 112161863598126)))) (.fork (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))) (.fork (leaf 131953073193006) (.fork (leaf 105565196386356) (leaf 13087703092))))) :=
  ⟨⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩,⟨(jointC h 22 0 55 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 131953475846196)))) (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 112163071557696) (.fork (leaf 113262583201856) (leaf 116561118134336))))) :=
  ⟨⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 37 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117660629778496) (leaf 131954281152576)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 113263388508236))) (.fork (leaf 131955086458956) (.fork (leaf 116562057658446) (leaf 131955220676686))))) :=
  ⟨⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩,⟨(jointC h 32 0 37 0 (by decide)),⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 55 0 (by decide)),⟨(jointC h 32 1 55 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩,⟨(jointC h 37 0 55 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131955623329876) (leaf 131955757547606)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963)))) (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2891787))))) :=
  ⟨⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3088395) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3530891))) (.fork (leaf 3580043) (.fork (leaf 3678219) (leaf 3678347))))) :=
  ⟨⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 19 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩,⟨(endpointC h 4 1 25 1 (by decide)),⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3793035) (.fork (leaf 4071435) (leaf 4071563)))) (.fork (.fork (leaf 18858770448) (leaf 20737818640)) (.fork (leaf 21543125008) (.fork (leaf 22482649104) (leaf 23690608656))))) :=
  ⟨⟨⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 4 1 38 1 (by decide)),⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),⟨(endpointC h 7 0 38 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764350480) (leaf 25301221392)) (.fork (leaf 25569656848) (.fork (leaf 28522446864) (leaf 28925100048)))) (.fork (.fork (leaf 29327753232) (.fork (leaf 29461970960) (leaf 30133059600))) (.fork (leaf 30938365968) (.fork (leaf 31609454608) (leaf 33354285072))))) :=
  ⟨⟨⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩,⟨(endpointC h 7 0 61 0 (by decide)),⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 25 1 (by decide)),⟨(endpointC h 7 0 26 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩,⟨(endpointC h 7 0 37 1 (by decide)),⟨(endpointC h 7 0 42 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236563) (leaf 2629779)) (.fork (leaf 2891923) (.fork (leaf 3022995) (leaf 3088531)))) (.fork (.fork (leaf 3481747) (leaf 3530899)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3678355))))) :=
  ⟨⟨⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 47 0 (by decide)),⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3842195) (leaf 3858579)) (.fork (leaf 4071571) (.fork (leaf 18321965080) (leaf 19127271448)))) (.fork (.fork (leaf 20335231000) (.fork (leaf 20737884184) (leaf 21543190552))) (.fork (leaf 22080061464) (.fork (leaf 22482714648) (leaf 23690674200))))) :=
  ⟨⟨⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 13 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 22 0 (by decide)),⟨(endpointC h 11 0 25 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩⟩,⟨(endpointC h 11 0 35 0 (by decide)),⟨(endpointC h 11 0 38 0 (by decide)),(endpointC h 11 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764416024) (leaf 25301286936)) (.fork (leaf 25569722392) (.fork (leaf 26911899672) (leaf 28522512408)))) (.fork (.fork (leaf 28790947864) (leaf 28925165592)) (.fork (leaf 29327818776) (.fork (leaf 29462036504) (leaf 30133125144))))) :=
  ⟨⟨⟨(endpointC h 11 0 55 0 (by decide)),(endpointC h 11 0 59 0 (by decide))⟩,⟨(endpointC h 11 0 61 0 (by decide)),⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 21 1 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩,⟨(endpointC h 11 0 25 1 (by decide)),⟨(endpointC h 11 0 26 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938431512) (leaf 31072649240)) (.fork (leaf 31609520152) (.fork (leaf 33354350616) (leaf 34293874712)))) (.fork (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2301987))) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795))))) :=
  ⟨⟨⟨(endpointC h 11 0 37 1 (by decide)),(endpointC h 11 0 38 1 (by decide))⟩,⟨(endpointC h 11 0 42 1 (by decide)),⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩,⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3023011)))) (.fork (.fork (leaf 3088419) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3481635) (leaf 3481763))))) :=
  ⟨⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩,⟨(endpointC h 16 0 47 0 (by decide)),⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 0 19 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3776547)))) (.fork (.fork (leaf 3776675) (.fork (leaf 3793059) (leaf 4071459))) (.fork (leaf 4071587) (.fork (leaf 18322145326) (leaf 18859016238))))) :=
  ⟨⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 37 1 (by decide)),⟨(endpointC h 16 1 38 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 22885548078) (.fork (leaf 23690854446) (leaf 24764596270)))) (.fork (.fork (leaf 25301467182) (leaf 26912079918)) (.fork (leaf 28522692654) (.fork (leaf 29327999022) (leaf 29462216750))))) :=
  ⟨⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩,⟨(endpointC h 22 0 41 0 (by decide)),⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 19 1 (by decide)),⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133305390) (leaf 30938611758)) (.fork (leaf 31072829486) (.fork (leaf 31609700398) (leaf 33354530862)))) (.fork (.fork (leaf 18322194484) (.fork (leaf 21543419956) (leaf 22080290868))) (.fork (leaf 23690903604) (.fork (leaf 24764645428) (leaf 25301516340))))) :=
  ⟨⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 38 1 (by decide)),⟨(endpointC h 22 0 42 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩⟩,⟨(endpointC h 25 0 47 0 (by decide)),⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 30133354548)))) (.fork (.fork (leaf 30938660916) (leaf 31609749556)) (.fork (leaf 33354580020) (.fork (leaf 18322292800) (leaf 18859163712))))) :=
  ⟨⟨⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 19 1 (by decide)),⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 42 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 23691001920) (.fork (leaf 24764743744) (leaf 25301614656)))) (.fork (.fork (leaf 26912227392) (.fork (leaf 28522840128) (leaf 28791275584))) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 29462364224))))) :=
  ⟨⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩,⟨(endpointC h 31 0 47 0 (by decide)),⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 7 1 (by decide)),⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 21 1 (by decide))⟩⟩,⟨(endpointC h 31 0 22 1 (by decide)),⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 26 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 31072976960) (.fork (leaf 31609847872) (leaf 33354678336)))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (.fork (leaf 2629699) (leaf 2629827))))) :=
  ⟨⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩,⟨(endpointC h 31 0 38 1 (by decide)),⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 11 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2891843) (.fork (leaf 3022915) (leaf 3023043)))) (.fork (.fork (leaf 3088451) (.fork (leaf 3285059) (leaf 3285187))) (.fork (leaf 3481795) (.fork (leaf 3530947) (leaf 3580099))))) :=
  ⟨⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩,⟨(endpointC h 32 1 19 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3793091)))) (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 18322391116) (.fork (leaf 18859262028) (leaf 20335657036))))) :=
  ⟨⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 37 0 7 0 (by decide)),⟨(endpointC h 37 0 11 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20738310220) (leaf 21543616588)) (.fork (leaf 24764842060) (.fork (leaf 25301712972) (leaf 25570148428)))) (.fork (.fork (leaf 28522938444) (.fork (leaf 28925591628) (leaf 29462462540))) (.fork (leaf 30133551180) (.fork (leaf 33354776652) (leaf 18322407502))))) :=
  ⟨⟨⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩,⟨(endpointC h 37 0 55 0 (by decide)),⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 19 1 (by decide)),⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 26 1 (by decide))⟩⟩,⟨(endpointC h 37 0 31 1 (by decide)),⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859278414) (leaf 21543632974)) (.fork (leaf 23691116622) (.fork (leaf 24764858446) (leaf 25301729358)))) (.fork (.fork (leaf 26912342094) (leaf 28522954830)) (.fork (leaf 28925608014) (.fork (leaf 30133567566) (leaf 30938873934))))) :=
  ⟨⟨⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 47 0 (by decide)),⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩,⟨(endpointC h 38 0 22 1 (by decide)),⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354793038) (leaf 21543682132)) (.fork (leaf 22080553044) (.fork (leaf 24764907604) (leaf 25301778516)))) (.fork (.fork (leaf 26912391252) (.fork (leaf 28523003988) (leaf 30133616724))) (.fork (leaf 30938923092) (.fork (leaf 33354842196) (leaf 22080569430))))) :=
  ⟨⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 35 0 (by decide)),⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 7 1 (by decide)),⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩,⟨(endpointC h 41 0 37 1 (by decide)),⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912407638) (leaf 28523020374)) (.fork (leaf 33354858582) (.fork (leaf 18322686064) (leaf 18859556976)))) (.fork (.fork (leaf 20335951984) (leaf 20738605168)) (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 23691395184))))) :=
  ⟨⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 26912620656) (.fork (leaf 28523233392) (leaf 28925886576)))) (.fork (.fork (leaf 29328539760) (.fork (leaf 30133846128) (leaf 30939152496))) (.fork (leaf 31073370224) (.fork (leaf 31610241136) (leaf 33355071600))))) :=
  ⟨⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 25 1 (by decide)),⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩⟩,⟨(endpointC h 55 0 38 1 (by decide)),⟨(endpointC h 55 0 42 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 11545476112387) (.fork (leaf 37934023614467) (leaf 37934560485379)))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4374789)) (.fork (leaf 8246941245443) (.fork (leaf 39033266823171) (leaf 12645390409731)))))) (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 13745036271623) (leaf 40133315338247)))) (.fork (.fork (leaf 40133852209159) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 653673445696395303623195672580) (leaf 4227337)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 44535522664463) (leaf 61028197326863)))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4342031) (.fork (leaf 4374799) (leaf 9346855575561))))) (.fork (.fork (.fork (leaf 18143082831885) (leaf 44531361898509)) (.fork (leaf 79715733987341) (.fork (leaf 79715733987337) (leaf 79716807745551)))) (.fork (.fork (leaf 79720028971023) (.fork (leaf 79716807745545) (leaf 79720029102097))) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 53331750035473) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908)))) (.fork (.fork (leaf 31339638366229) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4325653) (.fork (leaf 4342037) (leaf 17044108140551)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)))) (.fork (.fork (leaf 31339772583959) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4325655) (leaf 4342039))))) (.fork (.fork (.fork (leaf 4374807) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))) (.fork (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232))) (.fork (leaf 35737953378329) (.fork (leaf 53332286906393) (leaf 4227353)))))) (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4374809)))) (.fork (.fork (leaf 85214231765019) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 18144022454287)))) (.fork (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 35736342749209)) (.fork (leaf 53328528793625) (.fork (leaf 53328528793617) (leaf 53330676293663)))) (.fork (.fork (leaf 35736342732825) (leaf 53328528777241)) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 70925010083873) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677)))))) (.fork (.fork (.fork (.fork (leaf 30239724199943) (leaf 727958917284696616160911966214)) (.fork (leaf 34638307647527) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4210987) (leaf 95111044505643))))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781)))) (.fork (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005))) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749)))) (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 757673105447744466510940487698) (leaf 4210995)))))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 66528305684533)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4374837))))) (.fork (.fork (.fork (leaf 65425170161715) (leaf 65425170161687)) (.fork (leaf 100613300412471) (.fork (leaf 35738356228151) (leaf 66528439902263)))) (.fork (.fork (leaf 31339772813337) (.fork (leaf 66524279136309) (leaf 66524816023607))) (.fork (leaf 66524279136281) (.fork (leaf 35737953542169) (leaf 66524816023605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 70926620696633) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 35738356244535)))) (.fork (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 34638576148527) (leaf 787387293610796814962434359326)) (.fork (leaf 787387293610801321311109300254) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4358463) (leaf 35738356228129)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))))) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (.fork (leaf 4227397) (leaf 4243781))))) (.fork (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4342087)))))) (.fork (.fork (.fork (.fork (leaf 4391239) (leaf 48933166964745)) (.fork (leaf 57729796874249) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 812149115899509319876720771140) (leaf 66527500640329))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4391241) (.fork (leaf 817101480593356629586108497930) (leaf 4292939))) (.fork (leaf 4309323) (.fork (leaf 4342091) (leaf 61029271330887))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232104501263) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 53332689952847) (leaf 62129856716879)) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 44535523123217))))) (.fork (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62127843385361)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 836910939368709853920291733522) (leaf 4211027))) (.fork (leaf 4342099) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)))))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4342101)) (.fork (leaf 65427317907539) (.fork (leaf 65427317907527) (leaf 52232641372183)))) (.fork (.fork (leaf 118203876040775) (leaf 65427317907479)) (.fork (leaf 118205486719063) (.fork (leaf 65426780905495) (leaf 53332287348809))))) (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 52233044189211)))) (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 68725987057755))))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057693)) (.fork (leaf 68725718556701) (.fork (leaf 70926889394269) (leaf 53332690034775)))) (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))))) (.fork (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 866625127531762202371785605150) (.fork (leaf 70927023611999) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (leaf 4325727)) (.fork (leaf 53332690051105) (.fork (leaf 53332555735073) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)))) (.fork (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 124801482793059)) (.fork (leaf 124802288099427) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 64328745918563) (leaf 64328209031237)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 66527500755017)))))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (.fork (leaf 61030211084387) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 62129722712109))))) (.fork (.fork (.fork (leaf 68726792478765) (leaf 62129722662957)) (.fork (leaf 68727060930605) (.fork (leaf 68726792429613) (leaf 62129856929871)))) (.fork (.fork (leaf 62129856929839) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 62129856700463) (.fork (leaf 61030076637231) (leaf 906244044492244896076461097006)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 906244044492249402425136169038) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 911196409186092209084383756336)))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4334095) (leaf 4358513)))) (.fork (.fork (leaf 4391281) (.fork (leaf 65428794531939) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 65428660183123) (leaf 65428660183091)))))) (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159669) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 70926889590901)) (.fork (leaf 66528440377399) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 926053502972486242928262037558) (.fork (leaf 4211063) (leaf 4260215))) (.fork (leaf 4276599) (.fork (leaf 4325751) (leaf 4358519))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440393833) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827377979507)))) (.fork (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451))) (.fork (leaf 137997233135739) (.fork (leaf 68727732068411) (leaf 137997098901619)))))) (.fork (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 68727732084829)))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989))))) (.fork (.fork (.fork (leaf 4325757) (leaf 4358525)) (.fork (leaf 4391293) (.fork (leaf 69827243729007) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243532351) (leaf 69826975227999))) (.fork (leaf 4235779) (.fork (leaf 70927023841377) (leaf 70927023841345))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70926889590897)))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))))) (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 80823031193603)))) (.fork (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4505987)) (.fork (leaf 4538755) (.fork (leaf 4571523) (leaf 4596271)))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989)))) (.fork (.fork (leaf 4538757) (.fork (leaf 4571525) (leaf 78624276406403))) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943)))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888))))) (.fork (.fork (.fork (leaf 128106594902153) (leaf 4456841)) (.fork (leaf 4473225) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109))) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 112711552835717)))))) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 114912857825423)) (.fork (leaf 131405532487823) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4489615) (leaf 4571535)) (.fork (leaf 88520417992841) (.fork (leaf 114908697059465) (leaf 114909770817679)))) (.fork (.fork (leaf 88520417976457) (.fork (leaf 114909770817677) (leaf 114909770817673))) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 99516339626117) (leaf 117110136348821)))) (.fork (.fork (leaf 117110136283269) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493))) (.fork (leaf 4473237) (.fork (leaf 4522389) (leaf 87421711769627)))))) (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 120407060602907)) (.fork (leaf 87421577486363) (.fork (leaf 102815008776219) (leaf 120407194820635)))) (.fork (.fork (leaf 102814740209691) (leaf 120409073868827)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 88521223397525)))) (.fork (.fork (leaf 103914654638235) (.fork (leaf 121506840682651) (leaf 121506572230805))) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 87421577519247))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 106113677910161)) (.fork (leaf 106113677893777) (.fork (leaf 1030033819615609697566438064160) (leaf 1030033819615609698665949691936)))) (.fork (.fork (leaf 1030033819615609698666218192928) (leaf 1030033818471898054197563752480)) (.fork (leaf 4424097) (.fork (leaf 4456865) (leaf 4489633))))) (.fork (.fork (.fork (leaf 4522401) (leaf 4538785)) (.fork (leaf 4571553) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 100617059377319)))))) (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 101717107876007)))) (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 128104447385737) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064))))) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4555179) (.fork (leaf 97318390292525) (leaf 95119232770093))))) (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))))) (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4506029)) (.fork (leaf 4555181) (.fork (leaf 96218744414351) (leaf 96218744217647))))) (.fork (.fork (.fork (leaf 105015105871919) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782))) (.fork (leaf 140203773124783) (.fork (leaf 4407727) (leaf 4489647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766697)))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 101717107974323) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))) (.fork (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4424117) (leaf 4440501)))))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 4555189) (.fork (leaf 100617327796375) (leaf 1084509830362486425114991837238)))) (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 4407735) (leaf 4522423))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 106115288719529) (.fork (leaf 136901614297257) (leaf 106115288703145)))) (.fork (.fork (leaf 136901614280873) (.fork (leaf 105016045559963) (leaf 105015911211163))) (.fork (leaf 102816351084699) (.fork (leaf 138001260109979) (leaf 138001260044443)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115557187757) (leaf 103916399665325)) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 103915996946589)))) (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (.fork (leaf 140200686117047) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 140200551866551)) (.fork (leaf 140200551866543) (.fork (leaf 140200551833775) (leaf 140200551833759)))) (.fork (.fork (leaf 141304358510783) (.fork (leaf 106115691389089) (leaf 106115557171361))) (.fork (leaf 141300197728417) (.fork (leaf 141300197695649) (leaf 1109271653573446052925511303232)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 117111478853765) (leaf 125908377247941))) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 1119166712108022117865006071876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4473285) (.fork (leaf 4587973) (leaf 1124119076506712518494186946630)))) (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 114912455614601) (.fork (leaf 128106595147913) (leaf 114912455598217))))) (.fork (.fork (.fork (leaf 119311039013001) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 1134023805746833191920087416906)))) (.fork (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4440523))) (.fork (leaf 4489675) (.fork (leaf 4538827) (leaf 4587979)))))) (.fork (.fork (.fork (.fork (leaf 112713566560397) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))))) (.fork (.fork (.fork (leaf 4506061) (leaf 4538829)) (.fork (leaf 4587981) (.fork (leaf 131405666967751) (leaf 131405532717255)))) (.fork (.fork (leaf 113813078204559) (.fork (leaf 131405532717199) (leaf 1143928535577245169356555534414))) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (.fork (leaf 4587983) (leaf 114912858317001)))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132505178595473))))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132505178579089) (.fork (leaf 1148880900271092483463989821520) (leaf 4456913)))) (.fork (.fork (leaf 119311441764563) (leaf 121510330671189)) (.fork (leaf 1158785629363639204299945443412) (.fork (leaf 1158778375661147563935220793428) (leaf 4473301)))))) (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 4407767) (leaf 122610379350171)))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 120410684874907) (.fork (leaf 138003407790235) (leaf 121510733455565))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 1178595087991454503742496538716)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 140202699612367)))) (.fork (.fork (leaf 140202699579599) (.fork (leaf 140202699514015) (leaf 4563499))) (.fork (leaf 129207986053219) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (leaf 134705544192197)) (.fork (leaf 131407277777123) (.fork (leaf 128108608643271) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 132506789404841)) (.fork (leaf 128108608430249) (.fork (leaf 132506789388457) (leaf 128108474212521)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (leaf 1208304440598833875863278780520) (.fork (leaf 4424169) (leaf 4473321)))))) (.fork (.fork (.fork (.fork (leaf 4588009) (leaf 131407411962059)) (.fork (leaf 131407411962027) (.fork (leaf 138004481728715) (leaf 129207851638955)))) (.fork (.fork (leaf 132507057873069) (leaf 130307900154029)) (.fork (leaf 132507057823917) (.fork (leaf 132507057627309) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 140203907735787) (leaf 140203907735783)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 140203773485263) (.fork (leaf 140203773485231) (leaf 140203773452495))) (.fork (leaf 140203773452463) (.fork (leaf 140203773255855) (leaf 1223157303181730225354450518126)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358904047) (leaf 4407791)) (.fork (leaf 141303419363561) (.fork (leaf 132507192074449) (leaf 141303419347177)))) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))))) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017))) (.fork (leaf 138005152948451) (.fork (leaf 134706483716275) (leaf 134706483601589)))))) (.fork (.fork (.fork (.fork (leaf 134705544077493) (leaf 1238016210762704572061983604852)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4522485)))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 4497955))))) (.fork (.fork (.fork (leaf 140204578857083) (leaf 140204578791643)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331)))) (.fork (.fork (leaf 4465183) (.fork (leaf 141304358985919) (leaf 141304358756543))) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304359002353) (leaf 141304358969585)) (.fork (leaf 141304358904001) (.fork (leaf 141303956250817) (leaf 1267728283010415679234809266304)))) (.fork (.fork (leaf 4424193) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))))) (.fork (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1318945)))) (.fork (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1400875))) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 1581121)) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1646665)))) (.fork (.fork (leaf 1663051) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1876069) (.fork (leaf 1908841) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157))) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 2105473)) (.fork (leaf 118207231483921) (.fork (leaf 137998441078801) (leaf 100617058443311)))) (.fork (.fork (leaf 138000454344751) (leaf 99517815234611)) (.fork (leaf 138000722780211) (.fork (leaf 138000856997941) (leaf 138000991215671))))) (.fork (.fork (.fork (leaf 138003004481621) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12886040640)))))) (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825064971) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 112159850332176)))) (.fork (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976))) (.fork (leaf 131951059927056) (.fork (leaf 10201751576) (leaf 11678146606))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12886106176)) (.fork (leaf 13691412556) (.fork (leaf 13825630286) (leaf 14228283476)))) (.fork (.fork (leaf 14362501206) (leaf 16107331696)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 105563317338136)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 112160387203096)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (leaf 131951596797976) (.fork (leaf 11677319203) (leaf 11678277678)))))) (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 16107044899) (leaf 16107462768))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 112161863598126)))) (.fork (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))) (.fork (leaf 131953073193006) (.fork (leaf 105565196386356) (leaf 13087703092)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 131953475846196)))) (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 112163071557696) (.fork (leaf 113262583201856) (leaf 116561118134336))))) (.fork (.fork (.fork (leaf 117660629778496) (leaf 131954281152576)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 113263388508236))) (.fork (leaf 131955086458956) (.fork (leaf 116562057658446) (leaf 131955220676686)))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 131955757547606)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963)))) (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2891787))))) (.fork (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3088395) (.fork (leaf 3285003) (leaf 3285131)))) (.fork (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3530891))) (.fork (leaf 3580043) (.fork (leaf 3678219) (leaf 3678347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 3793035) (.fork (leaf 4071435) (leaf 4071563)))) (.fork (.fork (leaf 18858770448) (leaf 20737818640)) (.fork (leaf 21543125008) (.fork (leaf 22482649104) (leaf 23690608656))))) (.fork (.fork (.fork (leaf 24764350480) (leaf 25301221392)) (.fork (leaf 25569656848) (.fork (leaf 28522446864) (leaf 28925100048)))) (.fork (.fork (leaf 29327753232) (.fork (leaf 29461970960) (leaf 30133059600))) (.fork (leaf 30938365968) (.fork (leaf 31609454608) (leaf 33354285072)))))) (.fork (.fork (.fork (.fork (leaf 2236563) (leaf 2629779)) (.fork (leaf 2891923) (.fork (leaf 3022995) (leaf 3088531)))) (.fork (.fork (leaf 3481747) (leaf 3530899)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3678355))))) (.fork (.fork (.fork (leaf 3842195) (leaf 3858579)) (.fork (leaf 4071571) (.fork (leaf 18321965080) (leaf 19127271448)))) (.fork (.fork (leaf 20335231000) (.fork (leaf 20737884184) (leaf 21543190552))) (.fork (leaf 22080061464) (.fork (leaf 22482714648) (leaf 23690674200))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24764416024) (leaf 25301286936)) (.fork (leaf 25569722392) (.fork (leaf 26911899672) (leaf 28522512408)))) (.fork (.fork (leaf 28790947864) (leaf 28925165592)) (.fork (leaf 29327818776) (.fork (leaf 29462036504) (leaf 30133125144))))) (.fork (.fork (.fork (leaf 30938431512) (leaf 31072649240)) (.fork (leaf 31609520152) (.fork (leaf 33354350616) (leaf 34293874712)))) (.fork (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2301987))) (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795)))))) (.fork (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3023011)))) (.fork (.fork (leaf 3088419) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3481635) (leaf 3481763))))) (.fork (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3776547)))) (.fork (.fork (leaf 3776675) (.fork (leaf 3793059) (leaf 4071459))) (.fork (leaf 4071587) (.fork (leaf 18322145326) (leaf 18859016238))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 22885548078) (.fork (leaf 23690854446) (leaf 24764596270)))) (.fork (.fork (leaf 25301467182) (leaf 26912079918)) (.fork (leaf 28522692654) (.fork (leaf 29327999022) (leaf 29462216750))))) (.fork (.fork (.fork (leaf 30133305390) (leaf 30938611758)) (.fork (leaf 31072829486) (.fork (leaf 31609700398) (leaf 33354530862)))) (.fork (.fork (leaf 18322194484) (.fork (leaf 21543419956) (leaf 22080290868))) (.fork (leaf 23690903604) (.fork (leaf 24764645428) (leaf 25301516340)))))) (.fork (.fork (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 30133354548)))) (.fork (.fork (leaf 30938660916) (leaf 31609749556)) (.fork (leaf 33354580020) (.fork (leaf 18322292800) (leaf 18859163712))))) (.fork (.fork (.fork (leaf 21543518272) (leaf 22080389184)) (.fork (leaf 23691001920) (.fork (leaf 24764743744) (leaf 25301614656)))) (.fork (.fork (leaf 26912227392) (.fork (leaf 28522840128) (leaf 28791275584))) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 29462364224)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30133452864) (leaf 30938759232)) (.fork (leaf 31072976960) (.fork (leaf 31609847872) (leaf 33354678336)))) (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2302019) (.fork (leaf 2629699) (leaf 2629827))))) (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2891843) (.fork (leaf 3022915) (leaf 3023043)))) (.fork (.fork (leaf 3088451) (.fork (leaf 3285059) (leaf 3285187))) (.fork (leaf 3481795) (.fork (leaf 3530947) (leaf 3580099)))))) (.fork (.fork (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3793091)))) (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 18322391116) (.fork (leaf 18859262028) (leaf 20335657036))))) (.fork (.fork (.fork (leaf 20738310220) (leaf 21543616588)) (.fork (leaf 24764842060) (.fork (leaf 25301712972) (leaf 25570148428)))) (.fork (.fork (leaf 28522938444) (.fork (leaf 28925591628) (leaf 29462462540))) (.fork (leaf 30133551180) (.fork (leaf 33354776652) (leaf 18322407502))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18859278414) (leaf 21543632974)) (.fork (leaf 23691116622) (.fork (leaf 24764858446) (leaf 25301729358)))) (.fork (.fork (leaf 26912342094) (leaf 28522954830)) (.fork (leaf 28925608014) (.fork (leaf 30133567566) (leaf 30938873934))))) (.fork (.fork (.fork (leaf 33354793038) (leaf 21543682132)) (.fork (leaf 22080553044) (.fork (leaf 24764907604) (leaf 25301778516)))) (.fork (.fork (leaf 26912391252) (.fork (leaf 28523003988) (leaf 30133616724))) (.fork (leaf 30938923092) (.fork (leaf 33354842196) (leaf 22080569430)))))) (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 28523020374)) (.fork (leaf 33354858582) (.fork (leaf 18322686064) (leaf 18859556976)))) (.fork (.fork (leaf 20335951984) (leaf 20738605168)) (.fork (leaf 21543911536) (.fork (leaf 22080782448) (leaf 23691395184))))) (.fork (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 26912620656) (.fork (leaf 28523233392) (leaf 28925886576)))) (.fork (.fork (leaf 29328539760) (.fork (leaf 30133846128) (leaf 30939152496))) (.fork (leaf 31073370224) (.fork (leaf 31610241136) (leaf 33355071600))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,35421459800942293848067,43893531317140859200334999466348549,29856974738307892275596510602104839,329669314667782341886561420658827857941,29856945013238511299420266272559130,249914984625692740376979467474434691099,297767842154853557047076814216054706233,186104251986542214890497141950568992837,186104251986539797038821883895200616518,204715715923834479875035254791665913929,252573765106094788093570493781053444171,22717804197570936019325552790081615,2795589178279578608743152335584827031729545696354209435731,43567507215594198805125342282715221,252573765135816230549585931142220648534,42512821916204311943080085215842391,180786690887057399296261342489443831901,252573765106100831984798803976665862244,65041907921175605201674990179909239969990794612852,3763488851832612090560235606134,180786690887057399296261375476134842528,4536095224758256227553485590689,32886730854116157514563312765433374896712696565925,4496476306026850073976747790515,29856974738307891843248747082846391,2177945403340812686520137377560824216293596,2308629783299049774904388932634775343337704,233962301564917945434038904101108486378,36348613619248819020206102291976454,204715716399240931661029344854877540616,43567269502090665129625028923592971,252573765581478272060221599536183152909,180786691055417244786286724495748370703,3169205089899514502266808701200,281811994949073091083036218040371122449,281811264752620426047860531181550571794,281811994919366157507995793282596868371,34400878286054996355003299541553428,139864740117,140940972310,145237709079,143085244696,110339658010,3644650234838908657026756776219,35421207669742643482909,281815159004971260743622292214492959007,3644650234838908665822849798432,111951057189,42269670743487100654289191162679591,2951377208353343733151826252073,149531234602,139865002284,212692057483959033993285391561339703597,3347527697054309484932488565039,146311647538,281811264772426257750606996552715342132,2341300877964058310528334680027441021751607,285803329829589708031888176537700602169,285803329829589708179498157924395979066,1287211731688800043706501192404475069912759643485245756,15578396065443909484708332898619710,1050914916353882458183029599940074906718532,3723878398533872701730916634951,2991094064391856910206391095625,26854801702185222375792807223038283,28337441763843861025101,1393966071032206892330924618769496099524943,212692057929625910616795628322530791776,329668097554835392535778668967513035151,233962301564954213651349200758264304016,2206991148294064896001969964121238533673771585601999573414,26612502342227583945252916340986283,3169281252668872079474821173677,25962752021863400093065534578921904,25962752094399687139706233443357105,212692057335377215059369014069516308915,3624840776063483376198047175092,265862476112590165051119559366939251126,150071251383,265862232723678548598829126245079847353,25962722379003041012121119165551037,281815159004983351034998308820271501758,34401264525765547754731697400451521,209004190203027195483829063202642501465242642108880671530757198275,265862476172014914599720371987679809988,186104252075671479867369263687937561029,43162096766047774152942870219264454,2341300877964058310528334680080217579884999,43242750948432238402841872903016905,144701559242,40242836255903469238386607994999244,285803329997958015855437189731939979726,244588337056227926256283004403328782800,297767842768886324823232586211785707985,30830530399284353119650688324735442,252567355894381476621443718037472711124,3149471794041146863022618120661,1927442412807777112175977978291178477523414,281816538773338266188432059822844940759,13684705948629901569422196224456773687211400025942168353494864751148250003132090332445911690613208,13484457164011951976539242782879195143016921742629434182038000516099322377370715367323694889275865,12883710810158103264613765955497496253463505072487124235001959886338858723563201304820043372138970,329669314529129426577015202105607590364,285803329829594543882776625237187826141,297767842154862020708585894520412967391,29856945013238511299349896722158048,25962722349988821341376621411570147,2572460977348486104024838683130305644558490241680962549115025353198023222822407046451083731100515369143089664387392311781,138792767974,1644360053834124907879560590187592115753447,265862395022569459364472591800288678376,329669314667782341886507307093751009771,32454242362093741088905258800255470,2341300877963929563555027474510490168103407,22717804197572706780649241734025712,25962752089563983969351706162401779,25962752089568706389893164498194933,38332655688352675795925239965804255699359199475585305417304116340635811668185394271390564675934455961515276210679,4912455596463784758257670164985,285803329829589708179498160130666992122,2341300878207387803441047987334787848638973,25962682735907564155164629111149055]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 124763298481822871299440451806995528143987522122782872390139030804596238665454693438008205506556820343021993790048314052993524534434334700234762948949015543221220167759094979509134531307692156986008879287337678825182116575721448431326479474698205254026352858601988572282911206377309067017739631535771382662196688121779726374548179762515556260605980287252240170232001947418498814570661419764605774929755804291400936239216366242164795098132179827040891139326988282060482819102644422818038480169530915597958127861570514445391503123270190047971819926283652098896033702794697392127425208097003380226515048624949148266887376081979402790976361400083029938984280116583431119352937577969094269616040565778855201742217977347668015445123947423717596716709379606675200828891249764533049596726630046349092082413162801449241064004980353860847735414418186862145416438662026507036316491532099516397813072989077133809520033191028345456868745150180983264046127899965676153142657198565100136225895504145700317289506568039115068591063469106885519835331965234661346003270458147967892168521733317356214816452629235603060412224277134156552037869202487078981288779511515905705984485314188432117531889339902430452547623592328642992571856073037039916462539436719161482288386381588331526792278431994659830453733754854578124112299702470297129860371195010959549821630852738393878087843961721191243794817111571220905053674313002274094278807216322921773184330277669513271553865494264733317676141801873220239821722008048605780092959183347424127795173595476754135372450993198928258307012600214455475784960276586789858636755327505061974949134238200635099813316758547726545221103986136618594023728544252137048511325864763600947769303736329439116310238940560513337328139614774899378642562711781883798871910130156181642470712160860492109770739834495714535392727160785416094730947915319328341167973906550817977463891483890658792311659495061022241597460744391121565420725760191480568018965489400609982585427886853354977287589248176823308375157409807392772874437419488127176944864435950735621877960793017376062833034189151262183124427809333117050035288322342518766787555241240973146213994279485426323790475521799246761343871418993746364048277501164168610679989663447081611606160003526607873946085330459695916141603401916881228170010251470041896650646946714509671539941480045530545276408980854126804357723532740250959774587991738919039315637995870857556271948506741105505469581797424208741751127127358691999586281638936932547457684967094382900658043161133137131475245025877869590379355889824461229743953292197673471038266117820252352214837854729282564847895717397020823093569448025538122819773361869163520296359189160319053009639877088539639526349930074602305641514466033480950207190528082359826322298097966849139841458979726137598383052327549299918908068701827646920442021645954039959693481746756623945354808885406268519522942755277005841536953418904291448262658249033572644209294471048050234670856767813378285722647772613417485068794312562661323675446471986583723647350232075970122911223260616890001626351451481822235625269486127245574857130812721654660268546483776989875236034828972417723516023211381602131221609745917561023516969636562312231832399489462579449110655013843061584965095200528821959445959060014321524149604229936082587712691885931726986937605337255325833979406741007033809545952655298527668735425656108980884886955396275366266830)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [37321971159045143031472553543995905,29856945013238511299404873109770754,297767761025218770251015761027040023045,4679238939051051430737353543823117735972792028877909710577705793914337858991605697384103762941454565519757831,149533594120,36348603640774365979220955191317002,34887794776707811614253449079099916,25962752089563983807211123655053838,51428270719520867713969500001918527113850881878931659873849878,170160738060616469287952356139521020442,904032306555553959086944797447808493758212629883982365,281815158995077412869076037362729095710,3961659608259324773984574607905,42594189297145527381072347183256099,281815565128544398711162796566763541029,38332508895481726616569046721690272382884949243105051842002266543336705808949440522766219014191984661556659065394,35374632025900666463176820036080180,1646051899903802731511138035019433000856557829910819602299560609875405563643886153237755171381,4912455596463820795857493037622,329669314529129430118844100839923421752,4679261338139712333062191985677522945325924777032243751049333671168345171537845323735307699120385202799612486,18590801171759284891012964576669268309667606218158805854704211682238852053383350274412645198172743,291386100670714598491165256,22068687921332918247504166001185353,44542568424457712653901311507501643,154871207812487934389456438956676354641,19310735824332138836455026089267795,158193791331176021513731889299867832917,160191122265759653997735013575931204185,40242836263157024156124961383420507,212692057454248473050364196373801210461,127620898083944847390648480722466902625,419648661090526890975079115953658655372714329218106422110276293258,41945152189828673927506035142103693,285803329997958016003047171118635356814,308311653630080067805385359,2177967334304510441283648871111916238934672,112105111131177647265705785669461657551431950849430833198470975990053615655194296180813239255184806546,11374746783431099516390844318845697465395188378,66871550712212615023107106616113131618596494774944,996467079758656230223302957909122080314018,38133366589275718217158620500136612,65890369823881926331280968153000552614161647616849963492053671,30830976061325863755319075577107192,30830976061325863755319076650914555,3268289863133308068728265839360,543061503232797554718987713402705813088861971894065009575973917451,40242687689799242288995239051301646,291381968221724325689692943,1137509385371621685994188157317080332076561649256305425,6253303244507675187566603638521998049556854660722368189202,4912454387537965143628763894549,20690444829461180379031450849907478,281811264772433511600744658096270611223,34400779250852148744550678072136472,200727545010060170946699873308924908313,101031713531268881230498279541862830874,50624335660098023476615155178414544405868797761999454729933601,18323802792269171130713586863398074295342268152864224258460831481261074587660770205659774937305895,305741993383089884747231710163694392105,159519692467025821451359720850674422572,170155869668251019964563625116552663863,6253303221486749609255101075570689124501546654527303979879,1149015122710319903781200596694427109453173226636671777588859193434760817086536098830959022991,11280364530980378038400388012060403033425221266563219854256,30830530399284353119650679734309810,305741587804222453912633502745214981044,571196158951383946258348068936582107383893418058486123875057438083132950543017357018444580588709969236919,200727545010068635050768679594824766392,2911758290802529200292499755961,187428449716935442372303115347059610555,318948320472899266234236599074698809348287153365460231753086633639463874983250680690699407511762673531420922551047106,175343693509789389155090278548854354981881533545849869616589357474800494309061092977846519873725901633409571252249708692229952511]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1764032147552243278919391065087595651924470366526816293457700947072723984331528244421865944628634084154196980471269773695613035341305596955651098874696017662629484120933443022427514851973618572706617057771984384841169469839032160605979752708886096794007585510350649041692448344379293976033920992160899474587681194670794148871874732477681487556975198997964433149102200200026374007859660862350878521822372995750141388606824196847768882362208179075815846548931834710067422001622505171707966098912829863225029310435764800220079066930449490358034463507561496712136369617553563525632001844257729312425175233245122322743147019342577620387179921010659192842640733037086682061109378228216633856908852333114495823267059115747889526631019923346937140813598498345291912306766607671085513728351166689082377151928988570428592693999001700720934740130685603333980926542590663858820848074348603577797067731422470590586031639674989855091895384715414834430935966721075811554343907943833407660147804263192204967693288884006005855458375130472285138317985212804953857921059458112777550500228953086000127017750422607013112950744576424280487598719169333841491407190605597522906827160992140242169989694671219218370851497210171045671477365889201255178396174173631762741165916995682744069636458829549168666241493856512610231550982001585337306682360305659633633652037952200178259932960196238976018004244539511234715677466913341554496476610832786357532502800738063862817194757426229242257242102271991288553445283436621008007470906800819206745612092560662556623828276547702134275123853985331086100447355053977077755399283472921158200146633996281380736697609017138970859238979119199038988241885130419423604666251752761399392727139053330467129989866123812061391801142887867874219454055466202041744969291857036979586816219970408507565197128619540526614187966785137456531103205686449454761985341642894456625826112061947252671427829782138505510638563679382896011694989656844816881814222844590762447164119363260896448821441080707046779905016472571804387812389600961871281887981776323229057574817213744023174392855062416853601761188168799470928428483529395332546985664353700211730048347761661099760191077433232110222033999620930341455397245562705581675776673711450135783843968021238873961465806871785684620263340201721377887848300250289527855665878718534427664372572338100264399859911845044234878391035272230858872657220968961011751828828309161787787870657044175369196914107237484214166582430910094019579815441593614877726214473561404368935355868043689885020931400742093155512390699874180441745742633158047577662202568627491079607090619942061621105025070913804023522819609981728762401694670028433147010522404571008091491820339767330105917355904420919418458277171982285811445780166591245312833724034754528973083116295388422354451870974104073481486596971127993675057742026206726961495051302912086915775456940769229449695294443695517621302344578023204478289863800227672663062972216180346954938139479406912788205593744613278144475021621644809912786236734527514973245152486)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1306785320689915156710898442522113954550848,3941850149484205748954369037378,69429535443916032989149259904640700169359809320009,291121621541477460303176515840265360468,4476666848432088471460024292437,2572472060215022698725652291942604426428608142427127976527440815201289294602696917711499910842354251544347768051713807485,131790367764234644804062082148102216922365050180331505380557858995751228877994587570459480209431991441,217629081023492809168786585,28162401041108389009159823732939526211979085267549138076074713657096541346,3704068939758483449699226031384,6498104169677605975130035093969156021019379895109834140011926833730844,249905249039370008780885810517409273119,10750097204917298739114990341464076493489706304,1312267723505829476654262387133150275048798,2592650812638149386790424006675361584661778994278090490732587555133837382607349264432999531167484052596325346201856742807,1904778989944496737362874782211160702384589746831653498132118031741214795988735399,38874949480668483491228518455654650330280629964195642486599239603264492970,38934121151473680334024558197983027061862433030415668853818403652705743302455153963566505468247139319029654721963,464077284138100663542749727116677618898266335737483684641027691952,7194738725822560406459536748493076372785896023988553393324186774493010552427820999038983760543493214045381831879868889706116464838188355192859290976240422458879]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6507025539082526252199305665329578462075932590754888672048988706849311870571654601588301087749077832277797242654982108583884632502060419923858682459445686163501661165714786968625449510292249881905205029901274463593725305114161038342493574434076228648901898201752101529196455184326447396574274921164354454588708316231465518759787069675556208150190627293581800764357138963025281650930205931369093476127245683857263354413094685941629293005254815592838982934066301449227663188015704200055919377270087172655612733938527171003161027066237714177128636634866749536614135823028076415786997009917711008545243898842765551430922104986534059530124674529258757086012478539445079716829204946977326419651274088118011916160444368212210123802867430346507071656105994780515413721466366380417230153169377633811223604023071483219605784700933184862151847732549588150979440542467790290373910683451632338766877043699997621633524474041898382408016924282739791171462010527539593579774474287555480590478743557785713284193743655376037590094188084257617492870920922092919749457813353467229274541947896397965899516207811680058776810366614934569659329767668874437632449691612352253463392186451961974050832758936730767901151682046313072945498919783149290393843594272665993419418597290021099550310221137073751848309510371901764937436311269743307801495630627760684355034493274848318240202684590755229792529684476180060985405519178976158409893839088543313214362119217773212009360718573524903600492830264285251296151989698659859607512921899285599507838385879241167975230192137348979660914259573356412324869355935674498143849505145774682492172564939284626109785871404936267970311494790658025818866050436136731644708941449189818912559773388254866364292501750984613502084660824816685118346335145519656874153907271631022626439037893319357527017566508110365894675895995947727279928476953627058367998318326994086004220430598928087537443338809008659986645689322197001970803598574761097276360550513163453103887899620099094198000349683881033384823011801001398441665071895918738588223431884058635018579266271353525436321608830816328594970946214497324516531180303726199913792409267338082536865024293515992524663365883016094644334143078761560648384542249439396796464196439041446920111484924287410943002930913195050924142140919523308573374318699341856973111122079109917578066126316736937785931884682588819116070848841294476786845399764325563430015131237423368991751049591650714440262123730420769845119186022203775342280836748370674468982887503385870729742364840157627613208114941418659620114586158097904382296844551894380827887931215115680521289604362680485813678585394471898027250788301811127337112905174886070614120339546743944043808171124104539041367164698518651514036859818226600914430275480298277054396906649398067308651856031371714905509995338346306522803427607540)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [156866754083247740392089544685880350341,38332508895481726616569046721629549158615472833165804440597669680644321815742093037513357242133788975267716372114,1889929553713797513113377673847443754317354798387714328946474007717418415816447640,996463091831240340105977808857521179072155,265862475864968302991017218532130723485,24502874146735860711267074377717411,4912455596463784758249346537124,51428270575840276372559112687321471791061828871848341371885274,297767842768886324675532517439380133755,29856945022911245589494672979957628,4679238936043948876193226826426774849326566961653482401138057399451187497082270915610330462777069921913378691,265862476152207873676006382410477869016,70820753810901224522284898190233483659288632010217489636223567924282157876084735839482006988585539551,40242836263157024156072184019195874,17956680020471721734212239636795877916416809070655473893388947966792689454693371432491835864487907,2700651025758472944729545078836382235629540,571196158951383946258348068941106008905770007727776149612316267533764720909465372202699015956393453787109,1481023850745584433986752530820522935097318,422945898291531391359466150852622069994172609291737149155679410171,171476334573531860769539999293702772733,31399428325406234447974233628874751]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 188349715506412928504102489267696698699593615387533182423039197881908821409255174794469397433387150627582798129666817956836043758567870124420496393324157386110072415535126297108852579721952328058590813526837314290309428516012098255676536556336397557535991655850894041796532007296027016497246114135246949760373484568459915994846305459184901362042168441056484915028108595376220418409517613318383806204434351163482815582337626640614265942744811600849055307687969338908148558054870521110625995123069512994640677893012295804373314081039881565863912242246112835304344058454911605989950424016726173178935487542919275068327500548608706332078081572744579536733673129368439832179478510082344032016753195384704451186921534917691488329487869847707100993528069351216942926237071928032399557546922145984922726359584609236035798230458463537566976890555262189390503971222710665489122498950210971611994096309727214822165241162813761497583442373126517219736830089885585423341580262429793850462012178635486863925349358676476694329830633151806402940916850897281158966559486197923135625444909428368177943199491319662715225643851516872622350542867374724200562149511354319139897665853338374245389088866504620435286313274984313939547027596921096470023097125428339717322295751466626046898146755979887788399414140356300379486402696347813461244115227139652404627296674243855590076345101754902388569213226455038944744278658298899509343504689512385170585535890499064826535437855078000847993087355298075503882796993209627667376467720797799322316586615200308790151799828386323490440018182746687961230216506825937031006138728361667980863995773142273301612963584209142939432658557713965099647361052392507516638179140947186653082468092529300879305967631020423070859384899473535518443637282950266523625147816094239107482332300359879406700730114618556237424971789559883175449217630511950548522700275953689558656881194154564176607299464154060449175128065374241953080881657300650764823483029517634865658938162886273251096086800612361887952383250783518101349921120285182905581839514589416911590964313098110223776651925558297078734560220469303113181422501482284438888769562958471830709261592514538148698726625795319457962371286806584367809745787911100239211042348254194874082565820016196313659620482399990202499424854606114185967628617227111368770206046225279669773542391967677939638678179237552960348843497390063995533151883917825361203911147628683737125176034679593605654917480057262019999377345814738805977671116657037040659966991328053517650937781094839726654379298272070322849322614085991168895287421952421148055675180181179045416026313722978019606028939691222495159726736351776077196107090418813143497089099368367105664536947145268082757536746115321371802419692651478216667629851197450482978275862684424201959541422273786819540390638183844199492952391515748946521184011119511738076721054875705)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4679247899671058988939278610487857895638430523675732581336681004978111873414552305226949343094560317524514817,13918329530683751109684151723569068449746070833074927250207822427003805285639347892604673168873507,29775706427637671673137684370495569,252567355894381476621533790031094126753,522114914574412907308540571341284430963910453079090389059974084734473709515545327662546428564295725793701649891563684,265862475865002157194043504385235359912,249914984625692740376979467476850612470,38633507700882457469914509184789033234418584358318375045248346768998051809388776330832700646225834214927389268316,380176407275923842260080016913644009504578146004179293,38332325361829276314305690747942992264448195995622688012573621025918587299935004141309602189296156497630703229339,38332820835930419923720294285653910076523260144645778224795873976970024013155003627959390724604515659217253800447]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 9712007622383991500142759527053648935757239499284120220217602190004075191103890081040688321966167306234273047920228662714570343952300727138310120878500341301653007188124374232002390703406584007685640311830066764762195595912151478365171950551992318163829423056994362451000625835743994246449916661130874306686458970314900581233594080773700010014900153641736311735062457899881801932461573492688183302621281791194302792080193430727442759609445852098516414314985151086174783274108487841666596510842418554278895057143128485100570147295965638645812631546862160671325937965370873886781405701717341026623666416688615013940357610041242609433367198567183881016275806888746498503034649489463531786084410672408340108297542983799527956315361543466207063375152100599788889180115730880619025488343668635644945588019642583073044655549947027132821941109877937449184650069097530997568899690838659233739272483911870043517874097093574467622114816190729062360211056326338072570278247494552215351206613217795362513903642492514499868719440256320630222114150661214980751683445737685168263417221141823825065483752321396754723918487222409233469269427416401862606771505827634870852407889410994601280945958947444917918643475256311598461722537362526835554278033765846811995037576924847780199057366344084044559728747354541284038007732179861535057870486071987973325161162045754440043959947716377629123475759244804811988183936429993343108514222856704281835678161389472413311470492437083811232004615839275500325301949678055172908974464582982467770756304599922892017425256381638667971983748806805783995930662104412447313409672967116354180753829549342631159716178266307400518670645471742479132085908713630992132770146550670472397124114011921314857281311967844823914240290916997520855510276971241153397288624764037619366216159268697348679154006568851706840073171423551266239004361704001686719993310954414437591502373312167725397405679974461686987697030259039978054150707838001665015388132554242604386653170605699944261252183703941391418854087341710306098668407729460834109356922080509545929322856622415288510188989071744744952125444003131653992014361316485487178136473953439252233066012318492426939771229448702137410517096758405686804358039040608939901502606110058265731533452356108144709835950014973402095749811755919573007761549394579833340195986888998499141946359710232356753685276047110150149477112008572720458503009854160856786871178035318299794542920637745421594626846410588412264712513056101896330043345231145610178707443179052971150127753612211307943432324756237625147453872932681475401896956887195440226612061799965187514440274736421907748970545489186871594696403556069739673191247816188748663459960452639033303354791311202012219958004228580326546554264335446867599885453316425360241940912514957592425)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1644360053834124834132871930343372253207099,289791419692923541869961864077247126077,30506011845625926320801136804272702,8511596051213470725138587300491955979771685049737006939244541759929527004940325120767882464172614,4679299418448537588332328980172672229455974482577409115322737065073435527813973465040553175827399516478347859,32453915510862602248077773164026453,34401264537855543892709526683785816,42837340469862738669863241236421214,43486615319706200879726026239842913,18290427994834363934586461778384870434323481652273700888693173218014911286846596518432923690572390,18423927184579420814736150635020467441486150684920991686814863318503800019707886552809358821005927,44461359499843887198057040104987242,45110396607160740651623352146139756,45110475893359959425771834543512174,45434994447018386152554990564088431,138791066224,138791197297,138790017650,138790279795,138790804084,138791590517,138791852662,138792245879,138792639096,138793163385,138793425530,41944676733798531495709248820714107,41944914447302065171209562179836540,5120248157181329974775091894909,139867363966,139863956095,139865528960,139866053249,42269195287456958222492404841290371,145239022212,145240332933,145236662918,145237973639,145238629000,145238760073,145239808650,18056804412779057370414209150126880281016930087569642662217451280283297121938190136906904676440715,18056804412780514394324506279272575671788810845140941991980215542159356004339338958274162212313740,43893452030941640426186517068978829,146312370832,146312436369,146312960658,146313747091,18190303602524114250563898006762477288179599120216933460339141380772185854799480171283339806874260,140937829013,140939401878,140940909207,42593713841115384949275560861866648,142011308697,142013143706,142014454427,42918232394773811676058716882442908,143087671965,143085312670,143086885535,143085050528,143084984993,143085181602,143086754467,143086820004,143086951077,143087213222,143087278759,43242988661935772078342186262141608,144159054505,144159972010,144158792363,144158726829,144158988974,144160365231,147385981616,147385391793,147386440370,147384998579,147385916084,147387488949,147384343223,147387095736,148457953977,148461099706,148458740411,148459920061,18457301982014228010863275720033671302504937185511515056582521581749963320522060240036210067741375,44867007691916920606535985130707648,149531695809,149532220098,149533661892,18590801171760741914923261705814963700439486975730105184466975944114910935784499095779902734047941,150607010502,150605437639,150606224072,150605961929,18724300361504341771162653433304865316830275250806096652825901782727740786244640308789080328608459,18724300361505798795072950562450560707602156008377395982588666044603799668645789130156337864481484,43567923175537542188611362084788941,42269611266746657269405941041076942,42270799756893072633023721590889167,43811946032154885476094455557790416,44217594224227918884573400583510737,44542112777886345611356556604086994,44866631331544772338139712624663251,45191149885203199064922868645239508,45515668438861625791706024665815765,43812342201985809133755960339602134,45110416416619516040888584421907159,44217990394058842542234905365322456,44867027501375695995801217406474969,156864482255270293048355539223127792346,25963197756440607443559670334102236,40242836246231619887554211526122205,37159692081219635016118158491753182,30830976061325863755319075576126175,3644646608061341711345616722656,3644646609242095408873055230689,37322020676646271670718814619048674,32291636424574613711617968346077923,3169281252668908119266956417764,3169281252668872081673844431589,4437086614293784211702045219558,4437010451524426632295009491687,4437086614293820249297304689384,30830500683885788332523516058835689,30830500677841897104213320446417642,3723878398533908730527935634155,3723878398533872701730916670188,3723878398533908756916214700781,5070913132041662716939237071598,4952064843050818288247934425839,3723869935610413541557664488176,3763492480381300689683561192177,3723878398533908756920510716658,3644650234838872628229737814771,2674044787859293618926168251125,216680227991626147812073671582868937462,4912455596463784758257938602743,3307889435804919377075756276472,2753282622960706511864854682361,3466384448673483194015612345082,2733473164185317259833700915963,3723878398533908756920509668092,3248480404358026903089242708733,3248480404358026903088705837822,4714380351965818014969986161407,5051104882929962842485103205120,4575694797429831507103957064449,4575714142308998702820923480834,215350837716757361802056450171237145347,4575714142308998702820921645828,4575714142308998702819847904005,4575714142308980677426222144262,4912455596463820795851050588935,4912437462133768681051288771336,4892629212726920901417802078985,4120135278462438790265752263434,4120135278462438794664872778507,4833217762395335503453115128588,4120135273887592216790255016717,4595523601084369933855959292686,4120135278462438794663798774543,4437086614293820240499064183568,4437086614293820249297305213713,4437086614293820249295157205778,3169281252668908119269104425747,3644650234838908665829293300500,3644650234838908665829292251925,3307908780684086572792722692886,3149471793893482829642153794327,3248480404358026903089244674840,3248461060364195340917863095065,3248480403177309174984658393882,3248480404357900795702069697307,25962603507745050016945417319619356,40242687689799242252902669551704861,281816538773338265745710202053815704350,36348613544294680262278551577205535,3169272794910591342927906904864,40242836263157023597555461481077537,36348603640773628055414814773615394,4437085405367964597072870513443,25962722379003041012127721604520740,34401264525766285732600836907080485,40242836263157024156124960578116390,4679247900491678557192498836630099373908708393973729217480017855192644140677523639918543270239902350815894311,36348613619248818930118715507743528,8163025648281520866148170211313789987959610153,8163031092799391482312879225599747512035711786,170161873905298692911489821609418300203,4679238935770175331336143890129759797906273925246910059699164556124029072499411340788972082492269229370350380,265862475865004575045682733644121643822,4679261338139712328996575195894057594663333203460878850441084802005919285254840895405848117553200274316827440,26611551472501989533895802172480314,26611551472501989515868194491079483,154205296027628878716593712164361739068,281815240302981611722361493741374806845,5620457541502900817219817707998975871757130561,427423189157471362212268674586492106234950750161478750113621533837235126330152493663484523346392578581032638997918448042566760287861748975345046505270647626,2896563935180329289225474785376220488997802,4716004358017410849713709067577391592084678102493039624477847223274987138434482713268291163294054670831557610,2341300877963929563555027906908830953806827,4716004358017410849713709067577391592084678102493039624456895135802211314199114687506470529924267221895453676,265862476172014914599450145013847563245,2592650814141216639758841880377950066445526885462404817388756239895784107688447205458134117418010095406161051522145819643,7716885490487707738773357134265500004894120959]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 746447116141791061135791024782192872876854553214644239838838994445608481914579695644529966876400862114772501415004429489201665298254892243312651421071582961089340736426099990157132542068527871095183741548441968084946004809235231250425843645035015761134958101418841068258420227894449459401561632643679799278546590012269387895173926970027333418550146567100056701797017435246473533778131210714970602297884208754349200550814000090549039104586706281404590746261197830485520833103367484284021253285798305350242674479995378542287278771258186807947838885058220221457538711115574399007015926805764327847324290010746208959700805505446952331269967195380594967182534147064814533519642938825830754331840280908527540203743574967015898381612912752159184411843161834594763863453382899214267787263153408450627471287716729185355117078250203269721298127244063500311881742119662170526422159660676224606975330255499895432004247241023708029586745346225575088297732006295456478618081954865606590416470315778877837886617668189449888687957053667895144117470512956448919333048320039972113437002386086049748573505395227913630117733342361407580182563341874988996174449857250765740606446187634310746981934952536250947396861167104893024913747753934162352252957272323379998288472601522473341847435424549403963573842682284839013776725707392110903034067481822887203571604897246038118091116347249356633872147149901610984403447386017765102292315206565685066973367797033585007042831000534663263581057634722313389096317986348502103653442067611986595787309287350147217068641843062579051728681976468940104798348975959020619733715542732236694499942576826879951038955000822735524735613873689696426026100991156534520416599510921385594493746707368680245754741535870636459650311854968506702183801292753356035913764142734598426035880633515426885876400966982612630177485476057234124084867621915795374270123540061337327544492957929618182956657339640516991924830923767123417971322559662066573718458342293451395940263942469757897547684711355428505449190373996943991759185733739093512310242779825058905817185305212073864285929185773373275189720897811682978047763524314928193139522214902270671748716709072822211801360471859998077640588097705908480973365644691712969486633863880502296616415664314500810787950339357042908018530048794275527226301273228875677470985083283573438049404855705266999992735818873671029892845441089329555568189231650858971155441383920954446035419256384417498307828129329157025661897277607056872192552045648521057496993555855271158773168732049307205904105851888333844880569231224859328449180519757849537424227041598955640586218585740501203383941059701126858758155572122631015248829494339457600401399015219765027809760143016900808161922968485454727608494032087497279862577039978561180590762443269603118111534861862732468098615148461354461442885144803929972443365718732802123524740040544156956509171569983291781719740891037792266072128176156025587128503747800134400586504819542232674453544228351296344213872682161792761388918403426156935409363515311697232052750580174264818097759438716801617816958018528486442310098835274842040196886646781872743361155328388617786841613451796876722418393468875539547594491767692695894915501294678426966830141724845115585784901602783040498024702463368734200417833509502279003494485300664139680169014957985663314304131835247882192191856939669172028151581575680668268018927019611639978280578547045396602800693137470532798864804625504627979074690871507886668366416827660230659660890700019090946725484349156812068258755248059548839614372705356801294772848642713852339652463741436270327660356515403821119896400547686970871230939221814951909686389383146028881905030870672489976604432600923536396323609838207288096367736547310876006246925617795526594010446)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [30506011845625926320801142173080590,3249065241645560758267713904626276611183346560012980766761251743996981,4679299415441101228795731051905599293455848233309399144916901495006805082279137970106444473827364724386405471,297762730957926502660739688002582125704,285803330275256584802972368094839118989,10544766670267242479508822560052658957732427532658234891407,163707095676245912167820605346989001079831575927959,36347989610424589072672802137447577,30830976061325863755319075576913051,18056804412779482410761061050209548346336443602771289986029003812583128713136875827713096942722205,81323718504464987008116628326254964576926462143687840917377231414184362125742489690402859835333139055861624315041,157130338340923956260304210153492876997173915688099,1481023850745307100354381416260042961984676,233962301564917944548451073376853662890,37484418632984506334753979539856555,2232718262727350530496443555711006407693678189157340587656695714002511487855083848518089153811,2814898823222011153470953464510555282021654,30830530399283615249872336041450776,305740289611161949215212099532488088858,571196158951383946258348068936582107383893419062846930445046274279660521252118000750602224294959972982047,8578361954309749943993136307794687294671672320861106753798477206137654981258765220031314830400856,244591987919657472651178308204752182617,40242836263157024156074383848742234,36348613544293942248382821322202460,163707095806914341065460975316924850280854010994016,1341079759840499971006083916684386130050996685400186209,36348613544294680244246560344677730,36348613544294975356125141701795172,461400631206431234477661951227390113600128874247605953203924052703950523637100,86967956537970872664733799844372633608718826347886,25962752094399687247816819930996079,2341268975356205881830385713793776831864176,297767842768886324380384625457659944305,3961659608259324773984574414194,150108592474272531833327114350434241418541315596438115926828251493505953172929626681283997168920796531,36348613619248818930129712503496054,1677031144686099795064038543006562897468792,37240900967143111301280301044538745,25962752094399687139712835882327418,2341280274929994897358997897899396608466299,26855039444711831132089280185310588,233962301564954213651349218352329399681,149835186133685597243213045472706734724157140714580146523325370101107875502502958249738775320428912003,18724300361504341771162653433304865316830446902281121922439458252167122376525891458366734199790981,265862475865002155865607695309296115079,233962301257902770176704795057203453320,233962301564917945138945061923259391369,32453885830526723783090145503747467,11280538137644487117459915507465246349910508161107757505935,18457301982014228010863275720033671302505108836986540326196078051189344910803311389613863938923922,285803329859305104825625751834766810515,281815159004971260741442338887001480597,233962301564951795799709984695933476246,233962301564951795799655930503409704343,369546073282943220349425811689477053850,32453905642403350847595833979313566,4728248039213607473803321072649480717419748767,265862476172013705378482625205320031648,751327671079381300143742187551609514912241527158021538,7780118503785325695701548030097547900811623020758045236429064233001126277023263450077793317213056997259320741,281815159173344405303593612030386642343,36348613619248819020208301852237224,36348613619248819020188510105640361,3666789717468756055520180534594975302442822852179804280407148453797294,5268825141150053860269454466479,7405832655303098032860191660972618321080153553078332104112,69726093695324427189389975321276534759968446057980973830973126982306480709415800142540881177113370033,4575714142308980684023291911603,1646051899903802731511138035027660523643163860121594448212347362400319242972054052554498219472,3248595254672217664877706354129,46826839702944776074259020208796829101930893521090981702463574285910285782,30506011845625926320820933382348247,212690516020829156466243086382749720024,290164630272436950855851481,571203542257706451140066668328738707503181137082977808524282499647696453483615138525068303720760781938167,24285139904780777154977641503847382397210768611598210416964089327143027762896365428223]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 107872729522602587580989359937314527412169226754433932976519324240040268203735216624703402755116069813187599894814696950832056430565604734227769078358948688023377826619445368064320800049463353717374143292348201150782020198298412028299194636100095764864906126737281735788147182783585772677956505257600992590234045409100062850936381769182909105682980910076253879534875273966522072242110576569435144758791831571630823765843232162353653270901082630270783766269401398450582365951999272278140308864826733185628202044385263663138432148307768875273980325369736475578623616166027952769849972539211626183514391725765750886565193715754023705357013232307856896139761083795766662890815733508736247602788423898503750166462127288387184763060459054062875837203949047005028361826643404542052631192199770298762569851485768282261953523552575751254295461682095785818856399171835484569331786852607946081476987323572631810156107515918117103722473550909712406568625397942084416748177426401615262945376850723789423361230977479005811077490632583232990718823799781765022208096896633954164931551174383539605288525342292543156850676092662588508255109547476926909042408881520870473503947893742399531879402821280498310880118568452962337871997268673332639628103974304784912961381763964938624150528743605083156093946703243697375461347030486287844570041192247853459768854637521417509705747321861213008168230070444734570120752524636273788813300557024093741312057517945994468476148235789577137924863556578219770891141324382581281158945575495095145981338248280634125118850970571390216399409168819224938150877363866550149991814606506936354411060069077146304877572989354055708890229728519886289127054547599511364727916039606259448885294351607358911203767872768176705553260546012612409395971490472621327871202842743949362224583698187523416314803767933764927656474598490127880147253818441182696573311782658798864445278464260750515203487196117274191731089236745269686525485169653564913433365669138653947442032144852305648603676659098995472239514000602965345251493520492605072344118907262557246707865885296992753888800222897278452505233416794289632348988772055304939803305973148026548436413254342356156280775067892271139576073011253137277255633717535266712362663194896828685342630405616153048255753873727190216489101940877539661396783070957195357935033385354960615354927097243842943638248899371152293959622047016345212796671783304050688410819284014351265596125889195876213247597800645894938572558212479017827634985760872235209112286435229629836346419379990417345857737138073786035885762568577067471211589680132710741287304455876298743125436359385959114342353552507939385664749108937247489871069747965076466649255951504744422608578205655938675009146227379454703785937376185663263633080665300284549677187777543613566038715531271779490658121452820825693126748564277380574298969680139176656000458455408688814657832265415422328977939288036435880216676592902222033546742469201012208142649882057559035245093112598239823932378020375603588363481567609448429324782120027946208869825263968571489222843037149060907741094836267245935857125558534649337704896425074)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [233962301564917944548577176378059791885,45191318289781158529746954191281679,10544766676478624438165159962418319496776630366195948199443,36348613544294532688325962169228821,29856974723799896564157659196333591,34401432955729326045929113350577691,180786690877146625427060645501893615135,4912455596463820727671933410852,3248480403915305045320213470760,348928272010818129802198241841128775210,1039013189845394375627268957579584470186973272672974479888249726553894920880511345357700046421,40242836263157024156074383580241494,26611393006504373730557868005105240,3248480404358008888690196356698,88431287059663199562113333663126607758584455470683,5476929649892202222477537255004,38332325388709767870038779304823102612972621174620102323322845524294005338826143610757952846936922496941720444510,44866938387828230500183356050054751,5358087406120805716087221329505,14117795160804815050362431677701730,397739251164516792961965669,115654519539296047557230777772704013927,233962301535226727747097546739365715560,245260739499398512666779906751748644458,2814859607507293618933214021940750292459118,446096283949101959950212721,26611551472501694385977413647638131,8438462950027488275032746026442357,11683460271360928952060639893888632,233962301535207383458027994200604155514,52093929536524157820542,244591987919657471765212080543328804479,18057399242702988621141247064088732507529050208429711046732027654750065459099795661381024752967296,138253991962742876746046859520825106050,4679261338960131648465178200966491831972858475647239012445245711474551339643239131712976935691531130889150083,19148843016445345784024781799431814,314018409584281299522358486842477271471432448831643219182604690605857265047545898829413059020392095131344173166337671,244588336937369965121498335071832546953,29856945013238511299404877673176715,26449272401930184010181749831212684,236968727547448260767086522290024252662352056466834517009813839505,28559851264039846780347651235782291,233962301555014424824607943530302185110,289791500574969112473386972039515610775,446104400660633770826768024,29938074632308680851132003371261596,289791500535351403996074101564446776990,180791640716103037802978328794078912160,233962301564917944400877120798183136929,3971604240612295381216374365859,3307889435804919377075757358759,285803329829580036330057194135986020009,36347989618887069809970807240138411,289786957275600186021736869247859728051,29856905399158139304706844298583733,12163081962518817783149456122192284835645991449880456339129,37484418636611283793597867063975610,204715715923878005484186006542571314875,25962752096817538851017280993009341,281815159094115033863545688613008449218,29856945013238510993142506262535875,10794834846150292915268020629002363708123717318,19914371984280752450276400072592597764486571597561891083544396689228626163215282314954,30506011845625926320801133582130892,34400957516636542958292661924273869,5138008103359584007850100112312975589191246060500003351206651818843846438123341291121918114282407025730232015,2955855452973851280429864148911689475487224643859534653605752498641157823613154884489172144094513466448302447021223374429118298955476,354244615769565360657607717522465988310,42090562382721712192308020120067896026654687727616027453084891701064916249106582887517194190548118409699978747607,36348613544293647100473243922865881,571196159351881515493518709385649339898786817687365675678595856518568202652173445895126922958198135693020,42090562382721712192308020120067896026654687727616027453084891701064916249112564413498220266609181676579965738717,29856974738307892383735682780536543,35995155070460478955784669179407727246856313803965047806104670818428460509495255235139774716575102573908396989933780075738447355463375075366535074966756661328453353,41965017434389698994899431035885241410077246356048445281603365106438446828,3763488853013491957046961413869,353584464743682867896637870471059152622,1377018814961397298710094143134070100016189727008235247,3723878398533908730527935536881,3644650234838872628229469380339,4437085412451604391172205092596,40242836263157024156127160138374902,252563705030939839788697532302248222455,25962752089563983933305310782463736,186104251956814728986137381747525164793,1287211732447319390403899406894977692659990164380327677,40242836263157024156133766066609918,42090562382721712192308020120067896026654687727616027453084891701064916249105918273519301732611630477372819611393,32453885800303577860326058170490629,42090562382721712192308020120067896026654687727616027453084891701064916249099271727812950872332470789438592622342,329669314667782341296247591502758715146,40242836263157023633650230003932939,4437086614293820233901189406476,354245183993957794326849152608494526222,180789044280397931634582743388680101648,24502874167286566609022247913332498,249905248999747460172139049569671028499,25962752079892577412450068075028244,37321971167507476194809173950996246,212690516010925636152086164764332400407,4337894957013678684594985274831816939668177183905445737082914241850703985852528551217562996995452550148258067858644377376,30506011840789337598627078824828706,29856974723800044570455812831878948,289791500574969112473224703885473128230,4679299415441101228795731051905599293455848233309399144916901495006805082279137970106444473827364724386406183,281811994919364948582176132473665363753,1238648568517947723548892820908859098155872715098780249492476421508113419112434774068072459190464409607979,45616896925980073706666155318349742097421567037619939129176519483848385327788204337937175894425093024738671534154885674147631,265862476172014913714006429475520651057,34401432877147376757435356195069747,354245183993957793293813470082250153781,42090562382721712192308020120067896026654687727616027453084891700699540839773857969312184402151796575646339145527,180786691055417244786286724494137728824,814236913868666059265335547311365320483297941468159803,41468604950067456089920,233962301564917944991317048532981882690,455767690506018993347862341,2703702151933648721566110949190,4912455596463262281318677258055,217345736613972643315494655005220215522602893882175507813550238570974802085628224397745994,26167211571718008235176068114893108655060827003631733006702399628390699822078285160270,48253138119920250582408170266570806516929153382488046807852699540383343224163588965021123125468359035206177496916,1731607410909717754647611365685371957189871832897572967561640576650351494076606827904484089686,25962752021862366931282220647489368,30506011840789780320504644432994137,35537218124944732582975341588062044,233962301564917944548451073376585031517,3723874771756449886640411516767,36347989616469661018706706166718305,29857420400348812579478538015907682,1000039293707990482145579727518641038089791857823555932692237351314664599799007223182335697998981919891372023962819218789507315252528564054105963,22068687851210498055109441380163437,30506011845625926320768148233297774,1137511577891686624730932940520992638815472457087590255,2177954044864248418350395662832740449394545,3723874771756359746468746927986,233962301564951795799818071074105237364,2177945402286097666895687446139895498153845,10397647096151864567876851001816482845327007452983586201462,180786690887019922300471196623978012536,281815159004980933183323050765439999865,233962301564954213651331188547771998074,30506011845625926320820924791431062,36348603698803543262561294213357506,233962301564951795799655915099240570819,154206999769849879935613096073354289092,2700778631646068291820592459300206359781319,69726994851540753455359994229957173211735750994944087888897547994836461982890734277003058187574812616,36348613544294975410161736666750922,28559851261621995177147189905334220,26286993318060046896767398479765453,981873342138933371907235151074264588857644951395213262,571196159151632730875994127213105444080355703765491950646870673354984017639088298436153818663607083311055,38332325388711408308082366564252078861807278899579890363240020973009090155190999586864460431793623943391995862995,573444380992426457156681908243846179452899148917406606724169953238557942843769019516941147103907639566332,180786690877146625427060645504041394173,204715715923878001794837172006498738174,16551684322915749845483449393913855]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 10322390290708459524771607826684205185132468640456111505982850487948570541994386406270898316100493762414452613917565535401340152240825591411891801210307609399537139348152072501505845941038619823011253187236549330660177234835595307709115733254308480041169364595472699193755546806930356705773041649278584051573683976135666183606858301850404233560749078075669775020166555173666229749252086435214795327865169071158312518494645035051820896086363066329164896147917053030063046247025198671757508823457609200572131115998229551106105142538636978374076218086505545466874583175014259483023750909805132299133710203192764211785790395702023801068487173759998010375166657123113855499179244005038668536144833098475310485627369658283153078666325891624432704830890180728971729555082045193997257785209980755486841006907426984238350831050479112060646336530331238395248771247025405799049251648002219862114613115077261648405675697214975337459993303121041233444514054894072010747364882363846856014536780476706098506639937204782765393676187397347666255131072064624912100682378513670691060882405225926846454204484160133067533628924288822161436288764462417219495180010568608534668846544726391324706669169468915311331132970746621271669962311597941941765894725827418262771840857384165783747802131174296809216558283528988780640325411448758984192052762762355040783829400379496404592482967737740712269618020012242160005114916030243536328089181930812128568810320983267348081030064865988356404933519567844658277308468773610496971181169035202290235205806897241211673654874708549663469117003008212480838114783804314024004438910761757210031857112586118685100704696053885506378852283103460761213007226109397139648612785821535290200668360145801185372232073958546606169911186694786729496479584531880081584839449062815075496925684356693826512154023039648061940986069993528523161638899982956922609116031522827337324431273347552468954979182310575815292121327079848239554241010357014960929796908366062180194642408244294670136310157521824082271230685625704117274689570453360827462553112562659198141396210917559311383753152605800764213021490338769194427211221808451666545002446144949017326558140588303512790151215615987066723274223737115156133513493561810091751095766791149892193954968585177181199878705175578957485598693282107993857056712889637171348539255632659027371860414349061447141041226658078961423621158084761282532066766385989185296809730380056638841053017934722237012351814876211687491000852793827917319047822891160562717240890355857218696829649750972017275341887175756707872535509754560261280885385071055731475039846624375958908057178998261201934652841775981862228192512500505121743022367473601221170436560828435178540521155859694558167654314546492939288399551664446644110866158201048341315704848303090972011735580259956840353871251492245004345411847467893515435463095020737633122070871636022272911689605409691968620820279988733257442255868132967625146256377418895434109256693451782515007755266949967356872021456629322900511028882931570691798095282044790836103425133955704132253801069487875877578069118434891807641964065926937206265889269528231471567963450322889675375802892617438692367861087284766408737596742112545223405822930000597740725052664018739760537864809542144589561309516728176754814800147173432073329255791933655492361273891478013951205792708770908030884303336246675360416549653721090272202835427925816867748554154996167351777900658057332762068147756453475500797082417998970383496904527816179741)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [29856945022911246021895213595140103,233962301564954213651349200745378914319,65541145388449276774979593194167406828237276113423875751984870279175331650084048562850309904931951874152679448594,329669314529129429971270148265547833365,281812643986184034713948628240204832790,2308629781919647840565619933301245562069018,134472424053356799471116692638978624781721787179035,29856974723800044570442618959863836,4912455596463658604682418626589,3169272790188170816862733475871,40242687687381390667784777257951264,8043350799936638727592340128559071832689072716861935984674,212690516020814649356425727430185984035,1287211729547928504647561370817046115738516938911129646,25962603507745050016945417319391279,2896650335486922270927977336381814061735984,3644646608061341673967591006258,25962722379007763540757770020626484,41378651200962255659681165497802805,281815889647099267244372945263656181814,2874765256281948936106044741713923188006967,25962722349988821341376621411344440,38332655688352675795925239965804255699359199516036744552876382046558895348922953481086797691910108505357930307641,265862475835275876673440246468148994107,3169280052597579674625787076674,30505942510100885079679265815666755,3723874771756197643273661882438,2341300879343272075559443289259857728184393,5620277838513471104152997434859958932336877651,285803573386873259675482277098955415648,35537218121317955232211248051069026,233962301564917945434038904113993883803,1039013189845394394625512931435190273293057094038250076939030802990532349416842482352283295939,28559851265248772599962280142053573,351586728002387962581041538487933837511,150928811496074615739299607304298299973264719821664076508376300357389092675196482027552095891976462539,218001829662727834746766376423557013708,343610791803286033674377261040223232206,199140794345482287699605245233434311203093951684817,23059329904700641910780984190823566856069161171,69145772936278731734951664150665021122499165477563439129906402159318797405495933886887862502861541960264114610388,265862476172035466043487901105787510999,54455112777958980427992,27422946905149826026989546490667226,37159692092101738334143883918811355,484814970777868088527397084,1426203646406363384273394835677,21905774902143333542426947486851294,23853123972658047144816119916896479,203386325559850936588295129537867522272,36835133924360283479665662222246113,36672854840491326993900825301065954,4912437462133696564074226688228,4437010451524300507314308260072,4437086614293658086721343987945,3644646608061449813135206031595,25963197755239945819309065552830700,36672854840491326993900826643243245,42090562382721712192308020120067896026654687727616027453084891701064916249106582887517194190548118414100709613806,42090562382721712192308020120067896026654687727616027453084891701064916249106582887517194190548082380902959784175,42090562382721712192308020120067896026654687727616027453084891701064916249106582887517188145181114544808704188656,42090562382721712192308020120067896026654687727616027453084891696680277440078567986967785097836092618860805595377,42090562382721712192308020120067896026654687727616027453084891701064916249104589045523516816738762699109558231282,3723874771756197649870732566771,36348613619248818930112118437978356,32453915507237153225034192329908469,5397655544949697129464526446839,5348137943378281918468561477880,5556111869978225804651614347513,5516497788721093635854842372346,36348613544293942230364024766210300,5159874335076400882013458014461,5437269626206829298261298422014,5476883707463961467058070397183,36348613619248818894087720539562241,28559851261621995051026607250612482,571198893916031695369284448360167459957624325640532094038030324671402326767706700107848110313199997395203,281815159094115033715935707226313072900,29856905399158139304706844298486021,28559851265248772509870494774731014,3723874771756197669658719723783,34400957528725801118401359754043656,29856905399157844589160423312761097,42090562382721712192308020120067896026654687727616027453084891699968790021108406347951065156580291674240362586378,265862475855098636879760462186579239179,19983776343617473274591194992452153018038886668,19983776327666737325172204517606521071232885005,42090562382721712192308020120067896026654687727616027453084891699968790021108406347951065156580291674240362586382,265862476172011286936547585587996533007,204715715923878000761675388690687992080,22068687872975737888951016173576465,4679238939051485335698093176858288893185134420729992959389993599242705418399122279060668156455324582838116627,1377018814961397311337922372282001047773227418799972628,1238648568618169896569156821354244908920350340692242915928373370969990434974226729279041366526111546188054,163706025371154781616953599482190788302644208738584,9927211731502073609389236856232294575735236542356047508469843638059023929613986406303574734997907581828178201,1287211731688832716795413882423629771671471279035392282,84326752130848025202156443741318815926038054926536247686986638274185805758783362549276744029692140645408644899099,1287202963437332084736957993318950218541094544068845853,949721497044107140588567874767767077735793825776128568900031942761919081444564493507770101761541171945758,1484751216127785373919611343037419485392744503099007263,447606166683197760683615782468577704922341420401486074406953394464,48552154674371923910946,26531461989010332435973467222422518450056278285954009166937114455216744375554261754147,25802961154425684034378669007363698860065375721309456846467684801564655268602308567332,55635704398676391731493,330041766593454182076883238,26773830569670458128924066040619303,41945072953197184699051416328708392,43893452080509369971880380652953897,44867007741484650152229848714682666,44866938387828230500183354170777899,44461359499843887198057044671308076,45110396607160740651623356712460589,28559851247114885305709853414301998,10794834846150292915268020629002363706244440367,4728297049179121278206568344148675895746470192,168090530201500326967235255770181145508164921729329,360820133009067404302299217844913682813145966939106738063778238660840349505143981545050606627714114759451286848913710914446926130,41965017434389698994899431035885241410077246356043609283158967218520301875,2430953611362396539340380868236401094297677196968004233141626540062892783187370292,69145772936278731734951670118908012109166251223717135027770572236290479094697758323067957725492681696511753560373,218001829662719371528303426259027861814,1682979849739198853268019147034928221256878345351426982579884656600583497596360645934270473034681329781114217651929347690804706822750272542056761,233962301564937288689874613543615078714,981873342138933371906910622617085846730924689570505019,388070205934956382462779712,26611551472500956498200064340238657,29856905399157844589200000361734468,30506011840789337598651277476897094,18056804412779057370414209150194291666819652993069502010166543018707528656960348220422022974513479,37402674907395443577681513712722250,5279133646005376947520297607501,2824649826625587333360740768346900105218909813675053030569340377621494119732639234572188306305017269457280799803411898703,42090562382721712192308020120067896026654687727616027453084891701064916249104589045523516816738690619524482441554,15387215854586837877755808768153240363604795534296157031039181722565266267270062992857530433118555,11304740793658620999348023434665588310933282274720942662026,30505982130226771309921205776720268,26611551490636024402067829469487510,180786691213895330479694563797010489751,194750936535881156862761511874672274102826211320219,101210694044,5138008103359584007850100112312975589191246060500003351206651818442416685678616799753774882392822270293811615,3723878398533908756912188170657,30506011845625926572969730588189091,7405898504718059491449995953462544420520416385173939134895,126048834611672275612690579424953423134458771561718583480735986008977127084941959807466613058733973942,69296538370262535139659086623038499135115089894669844298119446765315155486579510465156538226504048620972187689410,4912454387537406629095853564356,69726994851540753759005758351963066027972894620306217607084658721531491315898603332776211613906739653,126048834611672275612690579424953423134456160140271103656420301543096962640878911751210265239688946118,53062953329441061033007673468267678618553876596115697889029355120063396814440039693385918537192330015483650744779,1032592053138819281820618376544928710577862981230671407129654554532294776319970989575297848176193602429395,289786876145961771415217476801295688148,344805887039256266279387300823596204250355201864630496895671432815123793912751905746860410009370567930608034160681429,22554891247294107745196891917361622,244591987919657472651088220817162936791,36835133924360283479665671080616408,126048834611672275612690583043898112291349265295194129163264894699800126997990178363948404964495303129,15387509151457248375578889299712648643395796479450387405745101886529473820938413082958153681838554,2510123466684642972023163642691021133259231,43567457716127399983701145887613408,8511596051213470725138587300491955982584218969995406987224012719569789270668770986410903836140001,14011813002780625354232688093148710802618922822869539297333253616422801497582654621753927277859885007453395552148704639052519051686212744044511076863]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 14682925469144169170202950393969629941439466115915797443214598086416994295130609042398915113900024698322096947338376116398142087938121860048435536906924473837694501859628977010754045020246200212367766081928643089142770347480872868976159204688041328483238536404260348391218190844311639643721964989056223798250259838967078335734877990211050971913178586639619842330300232666888852890246470241576459753438414453279343720962008480382499400296325654254524573773618796152933846845951491359955245146817308333042530059313852433823820525307560971459073713955242902926666546802780623887471168115422523147882925446018376039746842978515571933929158513023440816438271112318720671790408249176293874184558201524499874410371300270577917232157556789343552633497071658146220874316518844022135772100745238817919474616225650063602738769874399357627185132423548890215110444001151996322255008048474593641046366395059589785237733916769952447070336147643398051832364479993798623494972914394079897497696413380767238672968432274082618688833723214895216913386216192225266841402901639352955660837016114823934208294593017474186853897396685388988359416077179632942086085557428875674820277641797871345843442635390871870690595809799048840756463449246238519017923352415421492697503062580913297306193665913247095155653555167027821076625505230442371955153072306759026862212045715389144185372278745083576158868946158380763119988182090393004005415388503553233903104866835661714463061226468398046770965322631800470406848951042379686771788447255041567837356624445589951794297534877845560608327329037642621259598341934602631047865087193069726660543104291259650761428587116429474541062577858192103677561051608298070828927339644531014594693869518883056529909370146392179451214071780584829266561886639687193190035973834925569115753074807148530403623494099396572206293510023294822484970542021435723801454478399501843510182508445820368735249959085380006322221463408036032193298247623785154782702005092322956488126933677095955461750151587124247775083961484113068870467845215444760193394852259943159633060007003774282357898888696353536461715107032569163510453754059414712768464472913164601095846315291797353939810432439748863914308376933985915490982853381393490123535939365652503439119357887915831609552086313575653096613265481089650399262885917622753841886982430157097372018945904910932503486349062097525242982215645440392410221611112400237424645202021174104189093163557259975687422576638733722382764654365917661710042741679338255594997911198565486027012539904099468866686773709674258441228493066885914573690314673861273724392217787713465906039319786419788660898574246375179426761343431469182112223227510601520431253654237257695067943256490103226907566471191675404367260341142840564229997214165403177156948485546927794733795522375554102384051857425641971872175729755872730799800059828661490182482801590245040728673514200680368485349661169575112973337502110982446989454449741376432092684232846966915659344103961077951001075076604502429419530145659708674997631859635155810543111204879821286786306861317643311969657164438721170010797192020539958000123235951383134615004687587747985416911446402306211855252886522909932414311979198900714217297461853973629873125974664458958689560473162612833773379801613396341429089324278386906002435508819212087775622842384781480395709343526065222717458079209211256669543088869301662268028447182438914813960362391092317322029977333807680723479074264926619638010980811171848521506896521853321206749760039721084174864267698691577007879985676420950975840301)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1878274001691690297632437441035861882108275511254201502864879578299582890919107990262470779403,2510172648931941859211061799782481381859853,1878274001205726645922158910641833912619529824888263014931609991652916175536533431834298655256,38095922673596185986178272218539250438070965167926787618850711985017403854571294661900698676728143410660260131031691596768063,2510080932200173278900439262844492977546052,69726994851540754001765262943067317527834547248601376830108760008060292298530538441576271402336625531,13045727517036719166927110706241671148081301497456006079401,26043812397297517586410870532744106,666200294627152110630648422114166472489783980890362935914512838286844756574210507897572751654531503917547639260947373,2824649826625587333360740768346900105218909813675053030569340377621494119732683846951621109021331171721813534343543497646,69726994908579253976721484457759955271896042504605055228496359673721399432746817679064609443201262511,69726994851540754487595548401020974815257205678234223882943884863835606504422740597517182105848751024,69726994851540754487551057098878597045105372825417653537245697777229613748695454819812967166215562161,8511596058176785570229727742174117149106391513341127340438314957948798473359728241770792570954674,69726994908579253976721462745638889916691909501873233539016690146223347868736076840505073557703861171,69726994851540753758961294189695936608930243362062881450469003047419885339307451620517172972125004724,8440646110385286984588085286333833747135848158120408498142793425923186605606131307519632060046291921660912565,69145772936278731734951670118908108457231195542947815999285893159788058255990819332690300047601550664140597601206,69726994851540754366089805266121677379377766518794416100819345038136122469833095981693836378746495927,69726994884134822260692826416613441871838180499313040930802785693363491247029565278102055841121280952,8511596051213470725138587300491955981780553788436681015679161804979732729832166290911867917411257,69145772936278731734951670118543858039938871342150416891756483364792606973668543172455585220775506110664621007802,69145772936278731734951670118908152921393462672366858650544136495944673911664930938666891199313809702782379336635,8511596056187006957367524741284858291042402273212642135539161053306629612684655527649357766697916,8511596056187371207784817065485655690149931683007637586821483329466864327511481572202833743291325,69726994851540753273264428358418915933036332189781786839206195363507971829100884789487164450383438782,69726994859690390544604868350661934556781530825912175931552247977930135918189258966869003866487235519,69726994859690390544723452115905040030771633345048834081181525737810880629466702043626803637774296000,9101173711790894884139085773086564811740207865209599496672090913739705938200862489360612088884054637649437633,9101175952629596184528893994311283974958387453511904978903900729251764765403810207263018077996161871082791874,60127369418428579171559035606605045713484291098692044125048672824098338373270398274399633861489401343954770830275,74556815046991010890867390653125316803471881559396873583399128446293964503028503618243222489136536636800265987012,8440646110385754243976398439908915971345139214916668241000802787828899630432502805189427335765064173070951365,69145772936278731734951666637645498052886967584691121622798255792751618330230908855419052947197330615048750605254,38014753284896273522375345358366514726468549408426064140039403706401534158142253684002041590583161913123410889302975124186055,7339766774710052659005440597172039472943340366569590857745491265859787048589856122262694141765661015012385736,60127369418424751382597013803870807652068201905735475228671055036803431797960753072088218132511904672980001727433,9101175952629596184534364732340845953348492085994738010699263357837398020570417870941045412021341022947746762,9101175952629596184528893994489147861363820229521671924043248302630548479925678267684777539215648621500408779,571203542124207261395920503159651894500571802757504297302130521929110106498260265581738938361682556199884,334955385490157646476317540798560300799094313966580413090441343511718872097229115961445943555786171320421363367388109,4640544229233920592755315663359393530579151234251197038828567069939583009399078587660293022195556636199569367747088458702,60127369418424751382499232595622650990216225286447680958269162278661137990642701586299977766257621624115175728079,9101175952629596184531380792922408945616625147709990088390482310412283461763826651090427293598801708191949776,69145772936278731734951670118847400054349141509481582814697658193955483042270439972651180909797209905227934835665,69446386386874329200802720382864015960370714968320696561282715911692927496857651529453294956336812867367498523602,9101175952629596184528893994489147861253392287973022903444292208834116072686460524130051354333048233919620051,81921844586568384494670444564713586230182837830941263663788655342880167569411699742671195894591850288801776772052,567688064431769064156810352689115323895119252395979508014085098553639146445725136886528803442787399415552311411450837,135618056532604915489559086100969764566938574422509817033069808487075261762058862228527852898591286230,360820133009067404302299217844913682813145966939106738063778238660840349505143981545050606627714114759451286849039829296736216023,26286993318060046896767403043169240,33752148233809870582060901936767962,15386820631307650831627267996210134659967792985872937458059118840710078447372914032130159330567131,80118163882995619818294489943280841173921739559539542799577347112114444783760328962087730998584865459017573573596,314022468031063424579173968605867670794105482187787789651508438580787627733038052904728209345260194873233474989433824,24989711416489013764852949767594978,2052702877929124645903210152585007542150117,281815159004974887521045105129060312039,180786691213895330036846605238414877673,82523071487756025043706285983253120398162171401114801437296294407970977651890742475267407481414352978002200077290,44047504442210061110586633849664818252195396878857379070920111752033632859244315313030745032201823354873739103761450806649855]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1716869815883193875149942855433196381443303222917762358313762017735628591653598870744470733966439396089197309443817614785963863879933872439920680363470282472856344508874770343747554145636577218426532938637151725679623313628361500635033598992539492115111264625206749855501452610299364622005536468675458198001537581611789919266408350549893427782680863000526965779420210398584670732379058856563077283828718366275207499980202433392398633782455427614680464940901575687883880958579807930840072771163662549371754632052279900840229658449967429424049388365738271385958489984694572792178683326995842055734695933734680873088498064916231302724924868280911738301880114402313145888625281911311762219134221324693416796417885444703369601062813256922669790457799490661004146566874976293123213924297017156931516002713599897341554622898395925909357010623549738289817360967937767174287602287661879342564975677352970701722716372712803602007022974145472976073664438104912323251952747502009600957488893626264579042792652864833695205624660631933539250308688248526033748453094618625900599285243635288745823733785351851857154868512203327192030771137118235854391529383732262730879214456356561702670222224778927207623845755420281616008286864654213196176185064649320387011008272646416002701959057043670796766957226973643479746198010525504937640630122849030130085303206572512409419152463633801558734801610338445974656786692833240519799659278786642747486558239182486536855841093025071053041638755053449297864159936994585106864901208191323060916914636008558300060779171785185180216427117785193003691805564332958987937868941598175308842905207001049802196308993187473975119694680571747775997330535770468847543784845795135578839085349653561523871447716331650545895529618957615814200106398986748776634782689163605043586338656842034665597163081552795295944802178539404502497976794990468859913495850399244814734817519130514824145315543928663633937656406100645605079113202092168958792353023109715709252593389300109794511203242886338801756014069724419303780820243873805166755103372506403771293985672117131319751625420200292486274099618889801067090448034140029565382197821503954762147157222949760260020061428693143939705970494693669559314058530175612545210756969837895773542269262291720183668650514785931964232132417987865233327501207406559756340492036644420309414559716431409696710125821805896333703145567061343338465600014399975813621196462430606016931885839229304205656674552647569420559725725615395651493943466302582079769032042212304805809820863685666940751788744970451857716486069795119257715928368036316765563266933381835410052148830937642985050064685084560439485398319647008603039721034568499133729365943899924776536548618543400875184637728327701072404583021052211498739196993735311477231853964035353354365214861575738954374374307203959303729717996521043127234424245419126171991031993391625386569205933174881278750631644907042387976493488363003334348441539068108868767610667171554608654110047092070534021489327860090336)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [68035303147321201763333,2902234423838251931440130062349815307674633,4437010450491282843585693623306,676029001627697357158609266331226054042380685758633747237393467288087495457618140794159595827340268659709906434237451,44542112788769777185016587359527948,82523071487756025043726656343016465259024855857998895218906809091907637014397103879760951294411986345064034051085,74556815046991010690598234182774721776739508288261111788042439527515997916868002110307485683109812385582885741582,656358961788357122003616001240847377536105369617375654178143993974588301736893417359271789151596116437346685269681225,126052639354888233484553625261946522581971615179233384061200783094958106157537872896596418664048206957,690804753951345286863213906368779909219285587985058289737874077314679641121929594773439945672922112025012391930602607,690804753951345286863213906372758737981237019856988638525601795089467789930201847148206102262427692400819437425501296,126048834534263415570936432673961552773231796397402322402079415688899591091982903350907903962935043207,15386820617878769862926476541178943136777125500352452026773501717144024626120853010951429796504718,1595471651057511637145781069908116348316134054427731238,1032623221595244408705463298145865912991511468936858434749532053458075788781298820829441092310155112064461,30830530399284353119661683441018318,30830500683885788332508126117275088,30830500683885788332508122896049617,8459249431308242196115155338410933559889070077299440103345967929954021065163892713306960305681749033368004076,567690619627742167618153328689986804049462326150865318760115730070730040071355358680152288910533183962186880276080122,3913190072610979096075637989227984874759630054743287652672400820383173719963805183]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 365728584965005606636185283818015092038369513784472133856138623231868869296117241770334461889374633059838499736716742701375232636173043454572011000536418403826740306942585623790380983245167444926221485499951183312277342941217207439987564254807895342277364600380208842901363025643816295841948818930763785755114640985935079837514810267747839918217307199954225472023833843363176779118602936521660906668801784287930123686801949239212792539650133006872463074088991867271420427971958403558059824512187741255792493612122304853106111759692345164851538375952467615406789348049866634579261477354496259033284707828553228921262396370673828251836684646423980152545929555365787743068870287727895890214389016073053896659115810751804888521433290082661927307461522116262477831740207040689265331367471057764901261555825779776887621273765219740792069544011738967183912501652404447869822602953529109927426371260220904274944970854237975564005370843123705154507566099848336497692955082007010962950777759341726691534784910679124116634173524860012906888940800424047864754608127072306839717308601243294610951889663487058860977288837934038591923057514561408894998356595118149625603120117216500903134998207706946394973967318581646044245869182856967874904855180166961074776118746738356265904884760314892255698103581946387406126171081462330828304887528387860456304947534707352539811431629237254053575102075123413054421085200029522780527215942777417467973807786636899475129347097517138646642662953723423350167134865798566224331973383686179825750077978578169190521972627239222634935444229483759676058453927293270804370146313516562565151624056382380048113189566533681540275897637948650368868084586177322508938930751491840656930152295370222955396289537435041083715899980406333809624697211018707675600901615796711472678793598650141196702064159550325882314622063651275701908503118915605984271692176854774843836794690428106851733127143447169469846681172121106905434791004627648236095849564271602474468428841362024227516801430383495423435478717656484702241744972381328987900817418046808191045655219975186973938429330509936737066262430703166321812544156433976156027106617486534662002306902817474612998579566151899935493976904637875967019147113508704625892202420167406573547098861108169931451002727980253214095763694952098339527957191570337415805485396947099726918661900411237194627276061704005704603994571828486088131514537021647329156118603150753548580629299929920605044263537917614847992914912877077495683140362462582514310176378982016084816447005641740964784632034071334938979748799895766539347033645436492805724834615161079864333421222043230878908970007833598156872624750790416809431516049609646737140510652091282079865282090770083331647857150478150702640538119417803606481273778586018292781989591468426730226995136326264)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1878274001691690305774068715534656872828110394677570023797925375102435049943469365818862708243,1256612733161647696611309664046162142802021298335852181550014726019751147709153614869029565767670852331034,36348603698803543262541502466762267,20562337986632928558477104404052649691380459063,3169272794910591327533938550365,15387285077501005064032424958733706369869581892145550768815458617479659194136402888420105606243948,27422996422752135257797150006945415,30506011840789780320482649636120236,877108569188086326858592593098039994441630826592665193215326004910,40242687687381390649757184340436682,103855923787075543592468197073193488692023233780086462067582667,9101173711790894859692167258461629422607384431835886203948030678441901865376967417608274672943285273658238787,21073691100040983135458043091511443127783781004330545746636651965547848327574506089589559034940490062505136109675405396518733,850780496270947030184113091622970377538553910440664842034571487089,20563339771272406733004353355619055951843272570,74556833403941651943681071455620196219509944812198338762178616460425262303181417505897774843777069553001217238908,126048834611672275612690579424953504019236893746263447530752414361820220139768653803479970799708907404,30912610779272366369140161559668622,395289707478386692770119820951905209438113617804914350438980183739313624932395594556803198214881237729809486521149328,4437085405367838472092169283474,69296079661573796304179763353275576151776140513644557431491196478376148077219338161533471861046948901086786856878,29856974723800044570458016686974895,15386820617877251900878172814429941681444534802484700188829810218313820540794783731737549133162422,8458994099313207556662568768710397479464672164815674418393646966328415758799040638794568594172565743688853452,8458994099313207556662569254407275975833020094356569059740913401085427654293121479443277015058626692201424857,1032592053138819281819161226649218442317473092597140066225851734624628180969573265961877540326955259373532,2510136091185794254192032651913782892799980,9101173711790894859692167258639492404387120041312876402439057871446405476227080277713127575900396962254530541,567673484587643897938950534303822078385987436306714811629409098580907199532210601374886688618809974065469260501723126,8459372617269061975346735997736364823661758652261820242377662191573842179917882625387772893999169782474188799]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 21106048784591020369137273628877402556173354536751948816347862253755668061013153706365175791999613790167521661412282215666832746391601439184000943669174840235616858514240784403746158574057664888408591243794566123676949987138694763122215401001848779093801125250372163656384162091289697949748613756208576013139208591485932428423049206765596668585749574633953022977386079414476214878260919231109315035715177852167681820041508652639823751729545183673505459898295924654886933469106656185037970178314279542996921734844220267771828873576233326262698287513099877654063136319136634308504087694303169355163888119861693576150476299916718867247666399184746364302913819260988528773371202366851892305296402045773496493451608422249042528419090043334426161107964590020683746154564602615331111974789252662519876034306170408335353607982363263920588858945891045494320553630167717845646671475781624973049494473616443245171837651299025268972263225044635578831806008620430629042624674371759087288414231904092777293936216233986505387954330262162602170610833573589828786941841872139275897002139402042631838799041835886385249150773375841134143112060871194845845407405060609320381795163228167466669611965201413052831214764959814080386074041644350619912486913290283041931185730553252172878218197518592042158634377962390954015824647688425033509905573172822542844536657661850802133265562555582278471733970166507382568529084435422528089384098225626798812770972307016343194641106070742395233146487650247638218627548142206991911710081165531836158495470825922502352358114361147535448163744705020027469312715003290413821808237221146889591747245949558588143654099223966162883581129170688857468532900524368382318422030113999069422545138349579770859791153440830549267034848694485101419712271716915590242766427410673271677409116258027700467773351162168492031827706351202275555747069397348792907761154341329088239983178447513530408529357056041481241920150558963072759211615328784673183870684368094934508821210241597842049592840473793950107730012196086167921742116769908714778044121767942959491255500618671050859364028955904536209927317070241849294570117860734171159032662242792747440506682357051193921939915832962223293413994087586106277393051502808743580104687321316604776925436621210313121931065947343385279044711646947880407881868807232986942286542570409061920370128280675667672054424915373862192106744161284867568305353478246620170807698274010878701399040789595689639969359553240143357970492982662874044763548234052681942303600255731345955192379349648412664028612756139057585827748664243495977233277059137279923167274350184385090412898297478565853509077398284364373057945009951005776188348212757523538910064483939500775878275246133218437400187541930666140354930137419862777414638073630681291312925895357632794674899616587506914783569344783566046122370245060968110085438845317919361953597738496002726476057331440625386152)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [40242826342711010006213884897700016,25962752021863252519119547878779058,2069001871613459173593639282693170227161267,2836646320513669412425570823782266377971892,19179936792281565749173969120292328886955845957,21905774902142890748511584419686726,134829235715175826989186813722765879493314447223116,107066489577455947733575308234805715739897082639289666769103181,40242836263157024138059985339197774,25962722369331634455210688206874959,19180029382980763326010922409612572752151488848,36348603698803543136440712900684114,42090562382721712192308020120067896026654687727616027453084891701064916249106583698863105610330867330560053848404,135891462795786968380769168331928544981731524944666549703598162537293946756331914224020723163889510745,3644646608061215570974169540955,571203541823821860264391622153805004488997981133962788466496979310421600507213821963784601029395139897692,4679299417081505885355381186939036559071237702502136283755957410563706121861311316563990413951343003948919133,4679299417081505885361349430026371291101303086879005663246957879824556616746757119001535153960046880431909214,4679299417081505885361349065775953998777102289479898133837162884373274294470596884286708327915493404455315807,4679299417081505885361349430070835453368432505921656921490294036440212290858363095592686866219085522213644640,571203542291081248577545197236029213780054777393705646475858885023446426878711491759060319801646549936481,4679299417081505885357868167415966946873344830184629175609590843384630856836279847754434749739997788584913250,4035079456979082640215146482179936335280137979894031172097978123201162054351299053661990299533034386916197864132021692772,563979546506720717335901166481568892961137761186039210976038655606813587567066060149028020308970338180855608557807973,4679299417081505885361349369317968409047269620645821075011992047249342896367397079882397349619287967769143654,10073617123056273343372766304567602770873961395237871811345962291465799847522881205202628823215783328891382123,684648190483178808009561071531789588901604897786613251332836667038195014259612996298191542310849402979478282914867565,571203542124207261396649100333254788349241193383598124191806904192648167079244571117163022226403432180079,16458891953818143569227199245614054489710504310,6917763029367879500874520108036963128348301431069383086237022484296190138319155028636018432923211519292975482,2373971310124390039708249346681830655830396,4679299414620748675214311196528994041833424918192291580968278352794428601557823076603807685009468257887955325,9101175952629596184528893994489156908393787485689982534719144762948376367317754475736926416017601952779184512,2357306247030429951114795395460,2357312293725581489278889863559,40567315194272303165123300609862024,218001829662727834746910491611632871817,40288013329350044789130,1256566526722478551586978180893199817771250971690412082706277863910025566281986631776970551433002695633300,281815158995071367797147947480680507801,2351396536292033328735733374195833448542538683025396980138516855844431053216659149108569229977911134805985397416438002675061893474716,4679299417081505885361349369221620344102950389965452112399848700355402809595354132826991906886881877208181149,777482346053484954905163940705855960292023395642274941456554307019594635657694712553704131766351043558048275253872052598475392998101830053505443,2991094064390740015298436868518,3733735970368301969457898138024,281812644075325389539402783025867794858,69446386386874329200802720382863904790918348272617000167232557448656496009900087333583206546584510981944836729260,16713943599744963244903822275422637,5578377235679351487190367142665901507839857425442408691505590782614029518363321644665912406597089222183871281214198491568,119640662023906836391425387630265149878,36672854840491326993900829864470967,36348603698803543172465110799100344,18824324433768419273541641257101753,203386325648982618826492602999812237755,281815159173334733749390673818695248317,446104105512724192085256638,38133366589275718217158603318208959,159521964096906267765309424100031900097,3723878398533656491556548159938,14117795170477549340507207935502787,3248480404210434936088977516997,30507051718886294101131069737445830,36347989616469513300632329734072776,40242826342711010456573848172538313,157130338308266154443240226799142852143397593164237,9024147946090807727622075473611911299459689902508081424846,289791500822561956476607513468725766607,664947187384961409880155786303060662659702009088815340362033009768143386209384550309699333443153886135733042311965136,47371563053654512609745,29938936276057447385418354583808468,2232718261088179195756827433389410361164079755299887561481499808836885069343663664308846438870,314022468251266180682708227261518041481047373716774206766264434440436317794081645975082042472719504329672644033096151,16588313325583431688767631727135313202227570728449443882878860174905521060463999758766118241675736,571203542291081248576816555589217353929810256961772393892590339525353369317727663059707462290563039078875,93181702348395664878327935800807336741499735124446,348932491296809660466281005539713427936,281815158995067740428888890052562921954,150928811496074615739321842100413289530928839331916839507429989338793143279093378686700279249210812899,25962722379003040868005932969011684,159517501897453097896885473851262937573,16415090826825213277970147000060749493430135272,285804709538530755002259443099572316649,16321314946093317928468254013864119187902232663154862286635479973927743594741419690013247980808682,2308629781919687463113195265973909365991915,115709618668,2308629781919707270153823796044928323430893,7358114763638140117319162777901220590550960154495810089762876387509401742501183263930333721907314697957386736,26123742508572972952050,44541984052677983956524303715150323,94907467468653727685538685561496808479423160097708312990053488869297658983490246527801908918553534762009371407164832535040202906766705535479,27259962823594980837568265437481338040047180850598561487406544108868833482506214943227,571196159151632730875994127213105444080355703765688137014499686412056474388882374638185635569395216525820,233962301564946960096503583773004147197,356926357413390218944276217855892007423]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 18604736361100910432846264408330045221271891044032798282884275923165282074390247876113833053565511676743438221692252338397202879266291074874412728533333096202922190511550197352581309984972040632925461985113514944296289146990439990610632654971903930888042978777171169616504639081405595166546846483944968168208865873237664075855978013668717722243108903509542502187025518351778885655838820370713001557918825041386909401660399318389425254900534858429572487897514662119828541579882181924237412513279861859845599603540310561882484001232263234843409901606391691297475829830164520598883534134589387439547012511860401639578047111558854743332688637815410748896983458114724033550013383366428771506685412986981934187940922827767169286539745478209611592700336898269077120110878699481589651007538514898555554484962262583524761328455015238546738264346809040763323975768954730915039609368470548524260432425248136354578353360759305318340682685779456213905049132354563297999169497548561553984003222308505397784140296484848363642752448763813923560419407723619140635802513059988513455876358078839904122444882776375964883980852230760121980088367017405280722804355233951881474207862201737307412455758537249668193309801526091429299227307917021995016087499971736492481932892666975003039859645817886735491973944317710358681374939719760308570782359713599284930346209116290511103724661368825151421781231706699617519399911598035267510422801917837457536911297162045725817456693081679184383223438147941388025429152340164218232857291214605024275666647049692708655779541218046742636098655584702327001122846166270523610612447862493148316342853958507387317245161505414601480346878969774196060254543031322771671259350636866863348680234093314733176129132049059782262488379756970858734511052737576041999993600671685909899572281120476353832430379867568843156045551065141124225537962161960145276937710012090191087945687478417026860643457347873329665369385196754646928203104603968115054626547816607369890368619242191551465894101027589407123504024156607764018302598044675549233380597009929749866594444912518127556148045089509106288244564833547072447594923946490255723559136350336501174229382016959402844183858466033750569220593192719729449497959311443429155680296687067471709867184011171557409602877856836980291305233377229016127295691284201926160620869803293728307308194767129920577449267802658865829370632119318088085808338992967139809210676220248103719068560925621503435529459650072382431733260174916910075836641028977807577835903491612837411157176512495539438019499427879155880652877025081875367605366983030080462736502463090387746944397009599234750417865436035481432494300975410145976924358647918113078871616230535329726890309824756465178773994742833470448381923494458209159726173980447297229042480219650363315941230316942541171380345497550792240135583707683917741175496767561925713692894476169757366078684888836925886640344930502846428753621970394960847714056080696764101561113374877826599794688557256965212279987298466973071683699504522864352623712132241292617851499347529565256703781025881271849699752039154228966676492252326756108309954769505822911979853223221419778234679897780994024943820571568520925927964374133795532)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [28640545140307069604022170619488768,1110983119115099467690468077812353939766803589579351616768245645297705047729995941984207875008414238222852,2703769857682865580741826783750,30830500683886526202271074499340807,28559851261625537006045940329490952,9991414488785381249325662952131198711021709834,2703893177414832305747809315342,1677031144117637725396971433747280679774735,233962301564917944548577174166419581456,157130338095914005288192672682442951706350217079317,44461359549411616743750903688964630,45110396656728470197317215730117143,4496472679249391230081975822872,250574081778457597195904783995239508505,3169277632975053034082530241050,3169281252668854067275066944027,9101175952629596184531380792922387233495559792505857085658660620932613934265775087079686455039265822694550044,1110983119115099470177266511042679041539110405453902556284103629535271995750607284744246896672284153588253,2009142084206316353665429595411869469878814,9101173711790894859692167258639492404276692099764227381840101777649973068987862534158401391017796574673742367,3723874771756449818464516483617,2069001871613459173593639282677774916889123,14604573000965189430679737574402596,281815159173333524528423154010167716389,23773307682602680281098817367513705334549096998,48253138119920250582290017206043116386488478735951458793820823210365432731005321601172262988500323696280548256295,138856393785606277432975212465941412166211096685098,287035709996586099699186202904764825261540366580248654802065045879447150050840758257852696626246700608221759599320159023102274091,94907512945982050159321770105695307652834886796200125806369730373344965008432661260463227399628684795237144989239268278075930221973956831789,8511596051213470725138587300491955979771685049737006939244541759929705282813830154859744109636142,2060145019929749903983484873263,2024940591987773303985396872499998768300415608977433835387335737507102433489497605648941165104,2009110178921453277723011679075405555903025,122075109095213681902536587831865361094945295144477042564970379799153393530152248923624963134640901568192758271563724271846357945200219892275,28559851264043388645262002928757303,14901702353009220561866404942704525681070057105677228650330674050209310861341335764855279051360137206588625063435611438310545350514027065,348930787247542048227791371861170956858,426761587546799704031472188,26611719850481367213785215750384189,285804709508811731431063030512051759678,1053718575729995875105113833959558941624897860394658368,980554908393378670689491462723,20690444829461180379097427991800389,2824649826625587333360740768346900105218909813675053030569340377621494119732683792503118682595087390885239077886400506439,282480259840127418054408643319870990923,343615579006593158382684746884321716812,19473014846539531868895199793556046,159526183382859106899611815577998600784,134831242798593198850035110392935510854925107669597,2911754666534079754208972745310,22554980417666104367175560438426207,4679299416808099544759991676906457637039583342051025711950719419344455926128040703347139186219590842941811297,4679299418448704474562117383381133780491051905522228105421302153511976366531103060110003590674275937070197346,32291636445128713828308099138693731,200727544861498903604052904536343161445,184770399581520726975902191113914657382,2373971310124390039708249346470722543463016,14604573000963122890918333606111855,189999762744103641826122243552342881194195961358961,2024940591501883751070267544804803277534989241015070570867288985804858047226372022635012926066,43893452080508336954212252918065782,11585384212481979188521294394324400130182903093542693699542179558151503288284653981571461099794360811765239936575756985502478720871541369,22554980399532217126999318346279546,42090562382721712192308020120067896026656675511447034548296190191570589421096058081046118032320626818759742564987,285804709538522292373912157109630741116,289788985546274739647263435732494723710,2572472060365311082754304677552223304382066119454518028978944742615787655078589875004268108293797397608694368988647500416,343615417034572828358388701245549390465,26449440761775526821899136112110210,3228691499240032483407235754628,348932491227475346269392866984326146694,30506011845625926320794541882092167,289791501119667565757524818067067644557,44045426392708423376745509990834189796526607292371427986301054524028362976702146184698560379359633149347080914174036976708238,137394892148245466316869732586806952464659808135824,4679299418448537588350731822050782300995782973991551969320249820015449525373617704382007301633983703408552593,285804709479109633116561196507926571666,11196291815866810011968004041531986138970040979,671103750853148047257074386318708102316745718349825566403899930612556780236180989467732812545479654204609077935450776,87498540587371690445625227672005346570106548920778234463970068798158049673243342911156041354452249447,233962301535226727747097546726480325524,69726994851540752180342721479390192829866480911123589434835349205558889428007827809412535832597867472,447606166437992490392351740450328299844841674001001433064397712339,3169243775968500065764688538581,16950243382032016258489582540312572082906770393,45367538330288920574716538691165539063765787197044506059186195696501190896533884990680205266738875051136618849458684292082651,16950308711590272831140363584301844052973497309,18290428008263427184120467330469435534473221045360767618590850813492184319590408948140420832013278,291121621422635216531779983057375407072,204715715923878002532706965746575616995,10948041819568668418659565812798846891606825651020347424169588195146505209627900466939683953290218,285804709439495551859429021114890136556,26611719850481367339888204340014062,26611719848063515574542745813036016,18290427994834667632228154964930021328230704426157288741556065305081890548487737856332498567539697,200728275761249002707384825279825783795,25111423198109535113463581927990886201608145367638234334604279,38332325388706213320600401225888338802665093851518947654126549145492015221924970092948846705407059414654692469752,4679279258832113740544214525551400135444514066181908097421309456065052890247076564523001853855615927086853113,29856905399153564386058177745431547,1287211732447025380456542379216689491182803934688586749,4679299418448837973751864140192912231804943787737923993967117503658917256385764936638331786708396692358671359]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 13888217584482774071317737110141623114353140152482187174914081963557923143423503759621275796328155974736434794690919324008390245620786131812107069653567847892373696658543946027405793185610705876130684818812663269617701200473344684010289202995720079573315154910552974623305700484123844649730186788244113337724932934291650133457335622562646088613952156512155177120472678168513157979773134044169242756809257882356733995006570528834409635191613284989113215048090415006413200056342668836432832608631323514300681076388184522149316023243909290941612717592104414564281077080882733941467208185870864299612777726211864919216271490696001849785712360722765061379797588935466147393058453938844610479652022280606212347493138254054343582503380285671116816244011700584943999953096289143298198478536895923206206318487030881175640515324209148832592781298661681113643943356902919829910799422309612688117216828766281747552984082485093388779303251483277461767228942470189643885202430768470055930597591230157957879245434058481599814711779024879830221692074884556972020861277683261873562567213862149631287902716061649601438207507880580669781384810192791103230093301872187259272933855965960678609453918235501204547442058745438782812547094334203181102869694757532484211639995710027483575040201890814976444679354782114410888362848688476328179100106612933709960463090780006956579345652954103132268105725052534798361914813380211397918057553984515609230642039424181744145072780025057912044988879237072074358416939976120000740750604685527470344879498471557991127388132417398627883674062854847115423616728248757083985805510260682438634112255901528627502687460745310979350433464410689694421558897766156550625781009195345071409925864325299198087031684470769980375268666794254211355244542166568025781330523945285826238999057268151403814708913962040911852227346199902014644943689256904711636236333618733826762780646955747512735158180658053949268171951415866480715857175293365965326168682094147519975192855938401469115897502102878329587882430476327841306049524582342053123848989975963481191293889211899880543669846314936021389077609964870693142599420921818140691032201353833591058709008233124804082519529577236305571933889476405247076922249656763237133043658465286413624971438723279057568416898330214018874047708141127088286020357424753889364484104615427834891402316289231818166261356085381312611408842809859857832895556375157947014304368253751795466896829147806840544294691996120915521293569060475624559247468756820835025288504217015173344005177586618826503030360000018011415630092189936938534607631998822180814548496148779567480245195652613980316547314951951132582958486685389160618151310406439210745012797030603214524333753406304376679547818884274017074666383449540750913047717271947643694541475041615656303546878696749453703182313349427602024780373787150991633141389439124081640144538248718837864842666308246660794864014336426395255535451318871308445464571495104489024468408287504030163432223133022079216250093277058535032336861428557010428908280995178809707185860518056101011330116850136372241528506506667764537823817517877158939736330560253121022071513978044849981891056825504463305542625954218693686006320272656403941210405692121697124553311155650633)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [184603136999525951738633809038212691241302828897921722431000861434651398570084404308816794286626068633200791368789928990696267976950279154691,171944240902133045538681291045175439769163354789202099783277770353379100645035563548347404610747099418367442659794767996952154517668368591878,34400779244806634040559831465864200,25963197756447100751516811624721418,281811183622982011441178835392545434635,689573441257728119825040606800776661964829430110647822230123840832846825713713418972910993996416006785926735276911631,289786876145964189709578563828674341904,13070103765463135331502226614322835946057890073998031694866,26611719851690145459447255248677907,26611551471292030678585439728970773,265862394982954168886102676221156928534,60127369418424751382597013803870807652067649725576290638652149109840296122545613959833727521601609859518374718488,150108592474269049902805703584957024627445266877147133230379233923064609925278346869404508859907812377,22068687892321207279888501615799324,2341312177781236247344510581603462275345438,855727453299151705431290333532192108031511412372274419098173156383,2608810269265688781118967317744457423132746733817864549264316566679858344934616096,69726994904505182023926508780784848053023851969456108587048109719293123562093189275192523899332045986,199442100103220324197900882552799818984945902056254204029877982878467044037886062998170789,244591987919657471765212089342911491238,1922029796976808777469407530100312333364395,214361797195513923462562349997204615836440360370306504668861484474515595261319626337922221,371650874001726837348077884958028363025047593380275513972330116612076895904235556190175331032358892997912041528821468583910550702,199442100103220324197900882552799990636420927325867760499317364468748295187463716869352624,41945241321511058780127383565479089,252563705030939839641123597313348873394,1287211731421240107302125761329280839285126999873694901,282480259840117746647797676485285162166,29856974723799896870402433857531063,233962301564917945138836955728106532024,29856905399157844463046439606856890,116206206240139329057417435803308538627584361917919351707342648927064927059905365187948094453843078333,23372122954732139745694154737533679766850251970,2177973983284185192088931761632634967272643,5516518345920857878089835916487,3248500954916242623680628403401,30506011840787566422932642013621451,30505982130226771093715440998558924,289791501119667565757524826864502844621,122767958414488364830534942484661402723643870210598989016619960746294786057503492957618633984912239824,40242826342711009753972723345042641,335780076639634884809451485262268082749116676639597793953808450548226906465676049979231217586260786659345948044441888069169294547,8043506417340595883953073800094952226378098052310841273556,346274035255706510375227125340631608533,9101173711790894839320313643447048951695726781236165148980784183124241880431325119123603703992979257330609366,13069792502519798120268104824161392190054643256384710520028,2674044787859239593324167933149,353595011656118440685056017081438383326,5659251085311169823853140559271988537530913354072560750111060109435657505626115328968361046497501431914308003407281106146,32359594575104810892237610817837604829026347796100426760298556798824499276823333547239,5138008103359584007850100112312975589191246060500003351206651818442416679697090818715608087321825607757704426,3367464108536527704703445380333,233962301564954213651331188545892691182,265859879706664532434231938141869583600,25962682697221200165817739172130036,169495880129076463734144585420824390902,4679299414620748528527825602976496083892095302199220118541201243886294782444318879963146396686403154942733693,81757177277072145103562739208472833408,25962603507745049890820435007548802,233962301535226727746971428355734252931,29856945013238511299404872841342340,6459063306169865198537932948006977667090067497552344176738692394855875813536679265679993581817697862978481545,25962752060549764136460023461883274,571203541823821841861306836300841807115734289819240737131726825014564542672739369556474698034795662912908,571203541823821841861306836300841807115734289819240737126611479966588717748771413938671122540687242931634,2923872924840597328651607569360796778835379,1125563068936154430283264480819039556434881871089446324,30505942512518736718875538816249270,329669314667782341148691582941773868471,38483200975582471486264206512019074381788593927947314653672118266730221625824918979746817828448574806083445566967,63734730825568913770142909715428992548750677029877254077160586887555773631525862398159916953969644750453017259519]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 247929130555410602321901786553302851438740140353375905529656483847278278793328099253993216834421390125984711091885371215359690519455242655857862873177302328464854117346127569194335475058376657479662343437187489877775534665523820185502403128512931346589408117028332103187438246070598376078866384909636653390306335382280632660587538638297916475938861887746595582077699119366071083689247077134616946755444863250073455899337076471743091107813274256462066700489667449065948516594263681552177312967151856865288062455974320265839951130216229136860017197378847167658346772542950414496577852974834022022745938916617965650179092465244835631374173673541709959861098447703504222584361570876536381130451957312504792413734933133290917012762627151871890101008448103889941230819124555372819016252264575976485730456243190003410796560134126874245584155286948268562063768092965138642954112404117360335473156578737063850203905806841681566166298014164842409877526149555081858977966465452880185966961278215761217138869792586626424212912068514676338561861689274530635743283780310970650824657778368603777135147505226688935442568293092378585915478618866026150153803472854985180848777753675219752274379355294671349310154747687286599356652178082087451379253947014252454077556200211795239148551681511615030427492421855543865675750802686206653997753521975820890527294746193812978082521202424633124497119926341384638451343275736475400926299283091929153434279933125714342325958750019452190783119420759385394319373943201223841205128879260218672163956844585151478498287167227223006942257665684395258705663103278979462554210901533600648131598703551479416661719748866229720699669442521259535189408583034836925068634066412275893245954817176754793791508048784312645140478654790697156593237585010497232887637128410384817221019087300853473049374540126614326498053874077380038937765398284853701803761410501826974545787089998113521925710017052499721462946231880162638140071035282108224282209469940954454886098796428617132355767983932462801029101750611164062941401333059394213839707282304772053518722285922299724329121588840197713532532729976271043074236652726698947216479388106846408824619935087297511648576912272217570900333314601650975618551784963877420356613364135322842309580650266374196916592151627631314125220330940011708777777371941652496776482158947814028554711130282767176171123691134588446806250542154888278184041224651423491959290650604325012856107536677994067488356196735378372841491864300521727035358295937810804784734499335716344163064596373551127721992581888572858997893509779168244572270724048652726953323697902438710641661722846245071282362929229665045312106055658111057140752195535812260047969602693629717267044681931159042751287551547676371332904056812288263744897542288259962604892702658361541785291588793704070198712932730931222548533344892176184662308311908989367609114137968107575813193511964131560177297481647739493897892870156807995381377815803326177867387463282224865632138028048511521796865497204187518684591629374390319460767255788228817769419609107470515786138669567695276392227404412742)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [8511596051213470725138587300491955982383106497216831700900368093946407987733874652752385256042154,3169263123504034410500541165227,233962301555014424824553915727936794284,134831242885678234066250264449675252565867868827344,122767958524497757726131826084276991086426405993931285001960051595070278127212133612556182366202212065,122767958524497757726205942068087745607587257059149793051898033980473221602139468338427325606023770107,30587111768642706157157319204843519]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 34706923964390557644033091184426545035173363306802151737600589152993135626806636703894526708858625894819835005476875713606348430507210625624615250775773376211145832723489531330642985655483417869884748134043549291127079315617203023441228178341980174634627523437355307103536779698361267216444216887695905924833554346808759551940335335091633310339736495852667397997010498150888343833603516291071617001575085492048548784579466817786520583725871425816311793735255328401454136622950112348592924189638219914734668622410816346408469024663407960329901290167089491410722547319141425454457103398046652733217964405697584629928063683079113409215240041452118879148532006093362589981520765181959309075384814431500558988558958252501623610732097019994985243409724418761330735924346135120913303704994754217377888303230848983094001517293080100418096317543195661651600377732625084642824150326359000187120748239573939974503054428789375673532943266157671515146474104321048240602783015624285145199149903182891764230184116587818710142422117742139751651529568375039038671467301502889141661867727814556181548652147078607004349600529988548025419262216144256830184421610711533003177537843661678494987986032299928072974174869692066574374505875173078889953846281760159102424222880146982277659671774845779751410719803329681885405271001327032842519427368048540430519998428115118744869735409741930358707522429974335361244843515887359592071385002958945731420006239526165141541798493639483348946555285417607630384072050173018411241576800274036875302375609663971999283268844640991365204985600326557960308304804935581957244695283471042936348245078352818780944906370521841423452419862369563222934042111409154910276554474730257663835886687232338046869379191171569109117988922276680493864263523883743536282399538540572914717370459985899156733247383208169790524299432512526735001175280908420132358939592803109227042654706413467812538357199539869063600942258527451038681341539831275356901243540923603185205411597354489540476854646030530041795310607938560580373165116776616828549444227880840798802616212349935646576311391710345408390745753257193882942344652188234142556024514936163719158038034990110647468662567122398451927115113602828163186592352971667872096531694024689547058368929827885305403112064326733011948705243202709521807246909703600234915920185864693968103840600558634954695004231165661458444254699599910708378120388193131983486771630877813881580622856622419124592559505865973272363152431560136496879891338523218072154192894907054023493649058798877318490873020757580176493721736650114565261686355836221741720450282586911329700985585722574267455381989573853636105894480840753684953548884628081150666898234112324628960918172758922658749072834615028698651290910627497836433307277291503514694125168123012995220596)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [14986323062072480191178201426303343638479785887931065063715826610726352310450699903876487104802984,281811183622982011441178769421579333801,38332820824731696212831279698675885685168084085213195983318518742781125229617866750424370237532011793343332855978,5376877839217897864166669699565748296140178708312152700862779599003869158439020056878760284653373349456076610908863967406,4446988934242293590981405946035,1595389806252153703421801825166832420255186735115382964,8238818232178461097339317280913131297288005345633757906663471380441879641210799875061249272764525600493908184,12776226854801488610119259801968285851287942880127812219102,817167953395217140468063136722080418298262433166373302,14986323062072480191178202199352877410024150560156161090057253986168313476812945043559734684266985,3763488853013401896058120712682,3723874771756197669667310645739,7716738483852169672025054631319820729435828724,14986323062072480191178201868069052764077088763287879700760032268515082812634390395758571941900790,200602340649638467309850074452056441200032125432314,69726093646439542343261001857068535649403179571560884499230169902052955329390319651123813291818856956,370207279380390204532986466533078381053,24345959485256387231189072577246059680083570592020352205528825494260477054698402198014,24345959485256387231189072577246092606619333429264922145895342967579697638116646040063]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 3776890521485948021704185472927564119147834604549579527034027622817221751366773799434101475500993914025637572143020961664729747977599028239898630730128594271024401434610722107539131629707595407106832241134307608741546037176091647830533726092726916048016902899761517365689673861755366494394460863028004121813939643336303482343237848538155635289076064786027350660439442728712803238819785529041665243520207402174932410664438062727613081706774468543613184495979927488790622901020477637454456039716947550039055966761780655009602569589635076571073934644870288304698147103321136552294491943997916763808304624480988008412950726867376857544173359038246147670591311032525370060488596642186149324382768137127463170480990046844910060004607451548006221658407709651820163362192205848441136173284673717480399722051126691712000538652947190534655321488074913480129385744719575231581118316871644649564080093469891744046628198770826727476862394487831353828165277302118814406098598003231941140139326600225280512923232779911088030050365079476832648553248017014981700113966167056603555944143702334304041501281002054660834303763356698977332235374130108434937101303137937192185153914362600102496107708536316478071128652576321189239428933632174766473039494686376773684337133509047692796780037284658433543124005013629563224663401036952265233917784310818037945610378868141634366741039343345067799602944418692672183087601709835399794137245696766262183515343714071878181721859439615086677106608912264205561283680830861821647279651019436590418632859125709413653127035439385405476835616567893556118311895840578852695548236176752411377028481326458444140627975252243042005624028261536792181089682930042567243941178567703601517375877268654742184708916297279671324792205361325878078284854377133602547137220065456242062478157190239910757088106898286660370739049548221007084181539903740021508224801561999152255074558350841238592147276398284695035567114030816597343909980917473908192555887232450056282266905454707274882409215751665814332159614153758696052672609031695514082674725773136547628085789185525217856931369902183443601747330267550441571585868255219266243707057469628098827822457979807961321838148067248786432005531006555987152716230691212900915490984342719896909595774290660745028659479934508490985527179863624689124954209265858260107849727006875681581009231293449916341278594673618747931244432379970512272411176808337677828665090958013712468600799613509984151885862796292664400175762783911431679258098899100160091802286393851232765379697458992006530525487126728572816119642793714580153599881522519177544210348941029496055377865634734354409420850065659318676782511246537078209330105321608266029480948502716631538751468069783384716449437149046411911558793540391314445334757955044144717553230387932326105477282355279149995556528799677415485)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [40888108580341509579628606054511755468639773906698231529391062433676759426278005979304665942730777800695261278721,7339766774710519918403202588696904994321812878256498239691086273057184757905656792494701645529281400766837250,7339766774710052659008921859826907979438428042304208196559805973502055539473427626197162953754074559388168707,7339766774710052659008424536605323199715356677946224660202923831128526086351215516667736442445155124174238212,895967623865973224976250072896977474724528853340671212041318245521690487914342843767272722237764315230725,4991224191936219431107007575013642024980441150719998965990125041330958742911215602495707784405845084423172614,3169272790188116745079097405959,334955385490157646476317540798560300799097027843671912688771583456680013220069426976711544506505846107535553715089928,492563410275735563326268111879243243742189918868099286346692467756946615850490210864032582381325199744649602298655241,492563410275735563326268111879243243742185395408194829303525919519503097514357372634235164410501150922567612398416394,492563410275735563326268111879243243742189918868099289638505051421488195298199557024904173648058032508700725413523979,334955385490157646476317540798560300799097027843671912688771583456680013220069426976711544506505846107539952835342860,334955385490157646476317540798560300799097027843671912688771583456680013353890248337019744517517738389596037609271821,492563410275735563325433713423340756948907500752688570036309280519731085026258864763042805574821627278369792815378958,492563410275735563326268209660451491898847246832674383023666012575171897800397165299778264714415479412818375635743248,60127369418424751382601099812066817682176030613848703676209835842485775666361333072748789185497468808050136691217,40888108580341509579628606054511755468639773906698231529391062433676714824787609080367186974223599940306529792530,492563410275735563326702086101194940136708790428561259113444255814449149483160885959915965494923296364192000225948179,492563410275735563326268209665425209930168170128248161232065892088021496615841735646321288466079548597987973032686100,40888108580341509579628606054511755468639773906698231529391062433676714824787609080367186974223599924910682649109,1366734840804053956537292051786639048028694,3248500958310695756813893382679,492563410275735563326234810418583511664976789397167222859337412699389351109631735140970650278624559744183792652366360,34888101789465955160890588653892121,63885037550862884547224268766929756925977122692102014866739734799815956778308921954354731637086976064353919414810,454392716772978411588538381102120630145744987507270297900989847838299857339920361928926429060675821086632963519656475,45191318283739038639238790670103068,334955385490157646476317540798560300799097027843671912688771583456679647844660094250981993579252742790806712552108573,492563410275766923854387998312980509677751218248783102062741126820368535419037225963182951658558739125366695359787550,2069129481395296976457563914099343244440095,571201081400404509343776187201098649346254157063326812880285054670528993732771424593716811511695740613152,37023169332942814727939001494553905112723943143770612020315301007726470455468792884735857729238834886033366207709280460714530,4679238939051051430737353665269572607747203839296746539810367576439728109207084496124986254413104968301130275,35535793401932841019400216595935010331880763086520873744604092614070915872777054501773694229561170337998076065407602381664806,1508504949279214819344502988462843196411524573738431692723497339307259050629741727236840459917988700679356377811886748340629461381671,12357672544495327800070168481487611465003209308065232426790890203604931339734499361682807974464095155042861495855866686792566620601561640,20989287219498662785483556035788017549946698582666271946200899701340222246708442815960376539397839284468681965306978515252948547103994409,14901746715724326404118235819319502086785314348691045234981735815326341983661163198684687882646594429711030062446743685402001484068008490,131006139919995951570161404121289216810815663797819276820689221423748583324563807765989924226666067740180216440824963464781723264288972452395,60127369418424751382499232098299414584953042995089138799116032442352122243449654154255371901196122581228742357549,285804709201802601688288724543343112750,122074745675851534099091313169961417092678118757693511003859128984326793990843093058139309383158606568614084751035822694313764867287621415471,492563410275735563326268111879243243742189918868099286346491600501414242066047465602489937056009924370426753194242642,42269779679792558284298376375841365,3560994518423807360879811469738383960008336325607731810852993628092930362155028149831880356829044555925168714831548756617,397747368002151592428155641,3560994518423807360879811469738383960008336325607731810852993628092930362155028149831880356829044555925168734622758056701,1829385139413144554587182791296794877744114488272835090776318607129432880688560408946167362423,44542112788769039315264634093745016,690804753455907026010715170267144857538326443599690725546118742694038978434775140378462063044276976041126298453652345,1229707635402465072301412467728867982767271443272924447459253511010973117739782898559464589004105396106110,36349257348076330877596963707040639,719027789233926692341119366658805981706648840119551533443571507657140889314742579885142974062881159623555,74707121772284708061281946413232868824901574701249691711302710091482712034045792687412342302903477849973250438020,87771946927969566936171790450395116645583095007694729627563189233715509309426328958355733235902821324,44707944968897540329858041494455807620346067181625415202110338427240189266372312660189969841391136054713877812252423401616334,719027789233926692341119307369636795560616714303035225108997021770828900526320151647882217002300220748758,14652575074280106926597143305919156598369041406538752579727910187256016024256545409885462721573847,69726994908579253976602891646259878140806298373236465030482667966631979432883925994070320061572297698,30506011840787271275027462660731875,69726994851540752180335307165630103407682408425200285293775815425608974235515902040953404937279222770,74708332748519491807058487061597901998621480895953450520097888872251317471277698703926298828226264429406627935221,74558026023221966613972750048460264578558293848420325210698357936547135480194604118117806072948198907572847227897,1780226579303145461505565590424992415336752912531321650448178877555558545505937791638706596893587432765831720984474888944921012712447]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 180546112392227075078994384424949240584906827794366355679111887727367079931982467913758582406664306356032299808741002413532299701330367844238252916579621603800465468264261475994409849638146232864495304858246901174906844956770762162492147410359428189427556335757344358363881028134839597999681427275601776263850802569939659044813846371399802112801263429379497363798915156106977691834381805211748206636296732556432441368616355767023006384098624165495674516169060625077595654142821375917937374062479347335863143039477382524758540316873194260003231683024851895784726985401389869383954119534881279990705354925853496898433144773989578099345725571684048719667840947167013839660531431975769290973546723816914244097840368313397635235612716176578627267786104157452364095433457508401058716553957399566572278813722847396383505576668673259879886577380389010257498705321794904562811519282113804002687095956683755071920668091728910809007004216296948938298260706784866653647909736001779827636662001775428527469657277017733995868604179668666976309480851581870802376362911932739296972982562463968637596092400731444892200349828715910541387062462062717661682777079648628046338907851708683745597092783482615894096704272864970874230360624438130315115265599495289049165882653911053259024241502744976870896627996389770397952265761290148881868001814339695160855117440921354617024571775996680085975568301242148526641795716333828155476639340094694903061201155506910258606511323703834676590120988915055235185497330316341789256461226276558627536214310731988064899734110857173122988371145140486232954598089221071867997422317812249765822587991533417895169307790971695122928530343123364576811479080497926688498684144890464779432133573997982942372278007749801174205266486181149976862530671194540663583895387112081824557354266343047452214823020653970001898618190698338474281473363683050251694091054991527320853269502174478872935326344995595592789619359856145646284130497797556148137110132849736579255996858084009846602329932825229892686293596395039130659074426459197067948133325080692495306945962808850470787181117467713800086977741733703816650000409097490488886556417555020030014030994084774283151934654789095138747065130951131085781086946958945181521578329613660042723075751905821088829027768554306676824879739161328595516831310162570754229441825564244012564655159329126733989082226923099447386205862169935639513359571781018997664318113271883711800171155018262819896717917377410489023832311522865969420673802469816187958902907884884734077898182355745140489311258427524093854380892094802873032304776497302150557872432472096648634986582828115409440377568266785615753854191938876499121882330815353103611794483531497711661989632215734185280061562779138592763343870837940797913258136861104455881735622557092484315502833733694423051937715866486230720841687383255804976079953850808532835280378742675679837324836643142867376375513158896960378369120740055362320779434522744710543099725335156816990482970625175033724731319159462851000661421756778330429774851248376896537176163577480444868082186922)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [26287161677905389708484789324067929,1633829684531551966374825225222858351720828644397249597247383620711999449632605773458957251682,1595471651815824086181754016966977393485680878293202083,571203542291081248577970015243976380565668687669816113775783053028785838701116281008223085653773680489699,1307903929471516116502460695063994068514938579494355410613466652094711267949146212163217634734,492563410275735563326234810418583511664976789397167231086257597538822440531149412143095239216358061789414562082174384,28559851261624356414425221307577777,8018642357660675269057974701016938111557121075986252764347903678361662053745673591858997381462036501766452661,38483200975581104354310526103685543785501019648332001782746805751194965902539631397713755265606806022116559926710,38332820804573172279517190376323294050382789092183454774206093907044964995689757353535851871207866207531230672311,70000534789107595050719330363107949359523419698561738302413357268284976689869597781759429929771054520,4697656369089490277625796764933107495405271610657069948972773071516523991893036080654795881956391389946295737,571203541823821846835146373374852762227373957375234253519559497821336250209529379511490835396841602921914,4679299414620748569276005889045928977836767018089021078550473611253235061886660004510876070755591641337279931,4035080688893186631744244718726882333280897770863740374968472359746146235357518525261944614778934568258334307972395677116,573444380992369418655492769155968627007164188581089112466612250810407762027146815017187059070684299900349,573444380992369418655492717279302845155467830022691537153199801823211092221055717896148485773540674614718,4697656369089490277625796643508883800580439109421378256275722337269246442741673403782742521799366629753206207,4697656369089490277625796643516301731518114495990874130871197307383858047890253308659440514887255317140321728,571203541823821846835571347020937691323943267768171220994341600936455301707796995059483285597419942819265,69726994908579253976602891647143355607898365855198557494279023906823223200455203344978304139576587714,74556815046991010690598234181924804135485905212749514253702133329578552883182263377253257927049167003991266145731,4679299418448537588337302941111717047379927396234581280071166481065533946553039555675180945835121066553488836,69726994851540752787493453780778618567233908242288906807777782576378043884718232217352513869152630213,571203542291081248576330888373398590049729441385048260437760808100311604933410570383396027982205149099462,571203541823821846835146373373948136530207424598487605199179123541232578454329062604932573021779781596615,571203541823821846835449930209745829074011604738514861140394204828392512456516855344525029829223689336264,13070025969000541653738438386766624501671654856453500777929,281815159004974888111431009471082804683,736945747171349126025578845614183797605407658635910699459347662093927394601902345410882202914356386182609,6037059560827692040401541903271393669983499536253969551711786644017324676741373413245617234144981285175670236,14586126976150917571260151914105305217937657421685404920785926253646762401396321730116150093788643,405140209027516669821167540212807893308975432666996798309118706336509670406863604673565932210060294133973404820289022,42090562382721712192308020120067896026654687727616027453084891701064916249104589045523516816738816742304281376255]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 3501855432737971424049548070509302725198457687002339425769111541017448045831204007456168699712336598658647703402118190922145900766752266006060784853032068053823937531066069628788437314792344252200699960280244888776401812157289333507554624815222262667998884511280689487428403291696202942288597671854843987442709416109269223419263765356362138050874762133020183307607181887339395411293572660251940525849543840621426190932611902682446755548164388443523389881702500794505547439678955500221492145722717285032359636525173204685514881576244330763903482339168528684675198757480100263907245417656549386588001613996310081363259416341498039002256448257867947750706628467167717099983618295109148737948681746256835021161560973065411885421910932444133793229167481669124313046703641670011388405394059478565946692435289272874036202241731375370660663754723587620469911939143329627069755800035696081842387135709629898745395704850341468514831640990653543158085296035623222956420789003745468701111721044246282018951868234535672295338444425126585344600626309548875259710296766280111673767716722190736354643835985307469374022261091571915931656755233287811103896073428251061444180059190303035471499619499699569858300677027123289351176832907764904559485878671573120866873914761687183924352730365357884084850665906278604087748151675224390923364198223074661150173939861160632965974812499387344648462063044971641623198992490361119622530748334799402530648296316810249244765640251884091454937729412165479817387869241053325556066430246424072366557570453006789620516318917952757095500180392465248619466834561260082574904144296007523380947994374629647842269266415343762835822643320418149953224628451349613649660363940136912970368265563503508913025836567352402617029938789965792957242749959967972796103551088637095482210982442413793655973767326114288683858251122365080052114153732129452109390013193067727036878203499265024214540513655594156545248007677467249583793632653317106325590856267799189997545076718999839060049558545392777233897473516382085182400948455552384130730601715216811578389215936335735644768048182408970791362329019934348064163102373506556796615141047269048673742002670814277796528407067324842845168458212738871920181488610590931257654674673302058958237578885759459876497543403754871359646915190899892672388172894351748728495137417213047480428575939992700390355771903468761830042769105825406038300713760513483045311916201094685221180026599815721202047835442584036400487701511736417810647139308168752829451347441778548042066722329946704206957412925911037323661694304220905847681867339716305319692349705712994918823138351057441094545933017921793369314729691882834253432484497877153687154983528221896998542262060965450301381833270582477451134890538875060938053426889798704448759101379703377526896679774717664796684198120515532000929055382219962512069749388789015653061200257704756454132125640877324518663704408)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [5138008103359584007850100112312975589191246060500003351206651818977650909314525029971132423918297193960814080,172635677491535738355497951237193064503701744272401160180684303921130166764402475507590392393450931951990584729121146134105011869,13364630300459275581077350427249839229243026060363548604063,43567457716127400073773138435028640,42269779694300111129762071652251337,21905943300676663765053902180955857,28559851261625537006045940597929705,233962301564951795799764034488533235513,81921844586565923737435838173670422646087123822000190407870977844643373973983031489018749502019805638036260239162,233962301564951795799655928293380372283,4337686864567337169720907488416043617465047093176920412700260148671890669772403505654698994875691517128691315512694650689,281811183622982011441178789212788635458,1053718575729995875106898775138780968808814268788750149,285804709201802601688288722337874261831,4287430837577995073859285831052322698099877841631266787412467150189830002338893565762374453766386179252286580023655249737,4679299414620748528527825602976496082456491622146782124795080024010042958888234299795186162417585483904300883,8511596051213470725138587300491955979771685049737006939244541759929705268305982323620456064726908,895967623865973224976250072896977474657124045940763157197709205698805312820671636101281182704646645462913,1110983119115099470177266511064391162604465609586905288105793109204799493802171295485085456208169650993026,233962301555048275485372888293210634122,60127369418424751382601096828127399223456729861722625100137881846593157518757666448424837498040232529048908183435,32534797560062344927824392198829965,7798466497908066961330588715650915580403405498707739003008776146854623178168588770139542434798081677459568527,233962301564946962457776901598420678544,38332820804573171945699947339583455907483579368626439166321295556690271919218397964618213160592418373420892403601,4679299414620748528527825602976496082456491622146782124795080024010042958888964555672600451100227377687541650,4952060006904763897976054527891,4679299414620748528527825602976496082456451178935370132843124076622075104036253056449413924770543610468874132,4679299414620748528527825602976496082456451178935370132843124076622075104036253036642373296204459212082886549,4679299414620748528527825602976496082456451178935370132843124076622075104036253056477219956725650004386101143,4679299414620748528527825602976496082456451178935370010237491207908941359241904320333108322081977137153292184,4679299414620748528527825602976496082456451178935370132843124076622053323970684713988094010828785621481404313,38332820804573171945699947339583455907483579368626439166321295556690271919217068330974236171686106087415586338714,571203541823821841861306836300841806940484763053634034452818215709443241303334943374465485669629065017243,571203541823821841861306836300841806940484763053634034452818215709443241627853497032892122376394491672476,314022468031063424579173968605867670794104577562090623118329981947320752729285560010650713393073416022458123354748829,77713256278235214592935661812168560057889040629457423252340907030587781659265961386802796374920653739714039363486,79967857157698094491709563185086323604169695876409410328219906363258702323375985492527947413370031694624696940447,9853441257835171035721947873054066339468983678229989341611134472221930105623855899677333421962592314435155872,9706657346411806458978855335754732775258003518923219349691928786501167041554192871960852234563544270495659937,9780049302123488747350401604404399557363493598576604345651531629361548573589024385819092828263068292465407906,9486481479276759593864216529805732428941533279963064361813120257920022445449698330386130453464972204586416035,9559873434988441882235762798455399211047023359616449357772723100780403977484529844244371047164496226556164004,4679299414620748528527825602976496082456491622146782124795080024010042958888477698613950296745715050112726949,38332820804573171945699947339583455907483248057838551726540887289193231357567326550699448262637489919697675728806,184143670566310402752014524958843163624453683317679649990661296302155645828825894437734004640629903304563324910390121222744684455,44045426392708423376745509990834189796526607292371427986301054524028362976698492385992848371943716868086025280790590205835176,38332820804573171945699947339583455907483248057838552128250872435688262281497035912987668508188395433958307903401,4679299414620748528527825602976496082456451178935370132843124076622069659518382301626957882210740303791503274,9780049302123488747350401604404399557363493598576604345651531629361548573589024385819093861424860405711353771,4679299414620748528527825602976496082456491622146782124795080024010042958888477668897342806211011059822737324,4679299414620748528527825602976496082456491622146782124795080024010042958888802187451001232937794215843313581,1552867664385147857097757615409132535666454601024999211186732123236577336505770497771343014441335715398369518287037764542150681409454,38332820804573171945699947339583455907483579368626439166321295556690271919212415465051803457131541995330111387567,9780049302123488747350401604404399557363493598576604345651531629361548573589024385819092828389177879466981296,4679299414620748528527825602976496082456451178935370353522481960774814703936586064823459641573824689260836785,571203541823821841861306836300841806940484763053634034452818215709443241303334943374465395593238471096242,571203541823821841861306836300841806940488054464532293637107262024230889779347007272875985814148975015859,9706657346411806458978855335754732775258003518923219349691928786501167041554192871960853267725336383741605812,69726994851540752180335307165630103386289643927445560846291286097344145666907376314327981550616033205,69726994851540752180335307165630103386289643927445560846291286097344145637196815371478854953037051830,11585384208419955494031746051414648473662052619008728154672747733045922213949653106347479261722506292532811297957261982015171079832713143,4679299414620748528527825602976496082456451178935370132843124076577468169121320827556872669559987393070741432,571203541823821841861306836300841806940484763053634034452818215709443240654268119450859403206465566128057,2572472058110471574152593150819267959145289876191751461328539272811646644726844008083186444727848696211404345542271154106,8511596051213470725138587300491955979771685049737006939244541759929705268305982215514273530099643,12357672544495327800070168481487611465003209308065232426790894726954502231499406432089090492008422601869922565905836867698008184590546876,1508504949279305605266881000432726820409211587208414560124967006205455016678336668362511727984112592993370507154790673086017127430077,1508504949279214819344502988462843196411524573738431692723497339307242595182434004105094048743906416923886788151587304507710459983806,9633265390700124170607309067105065993152513439269834353777227659604283182226413624628606822982405663431440319,571203541823821841861306836300841806940484763053634046426171316250396957996293838887614885928681343137728,851172729022417140764008401923174455789611578593094268822842149701340910521863121733265075567024572315585,4679299414620748528527825602976496082456491622146782124825012309230046153314288871934700006576994220396099522,2562130941038199254198098023236966917825257956163674415015888526867520944569687583584663178752238308594254770580283579387090152044483,44045426392708423376745509990834189796526607292371427986368457683513453778492946588224940342690409678187116221851670446979012,4679299414620748528527825602976496082456451178935370132843124076577473615633277222469521060475171442471843781,38332820804573171945699947339583455907483248057838552128250872435322663859267807006470316527412730579510368516038,4679299414620748528527825602976496082456451178935370059283338115059409902835595505640518706273402376541026247,15991960439452630806904468276524562598976521459694735940025539724578684487861792940184316921843575907987266068414470619972027341355464648,1191613929833443380768739628569577986064101694172760998128736753156543850641353299108801140268217034454985,571203541823821841861306836300841806940484763053634034452818394131743701208521269780724377734730599217098,571203541823821841861306836300841806940484763053634034452818215709443241546713955097971247714796887455691,571203541823821841861306836300841806940484763053634076357724848727394373039064703175022874767210567546828,38332820804573171945699947339583455907483248057838555141578506402355208782279366856582620524117544308724094580685,200602162134785855818984475857304608685577465378766,656327998529500117551468461615356650896766890471747934615142012886900568114055718958615428411091200198371064412223439,16815741970008914239983919107045335599935502290,1633829684531551967280223958426736502782099304014289152788542724377057134947507585520463099862,5215428137016331144684048543014374504243321888443774498204875109899143743723451660288730796948990266548893483432748890082,434691713674781171982398861052048823243205117872037574567015823741812788349002459696274457620732978018209070560950243,3722385135804239147733306417988572202153942937659558280404909837876720838531080724496233434847495687925961793004913145829,99757478178645828038646971660450570450421823387624,898207368608171401039936862534055772627999895717888948944262082639239002509486269338352650158968722798570,60279455907613826293013574683973604513555721724273007915121427229679302155131687684428847239807931545271054481391,17886351970096723124808661401517800409508788212,4801684889536041860946850658223956013842200921876848352757016688362014180395444857113492716872984383617367017181178607605,60277676143726104498143976788569816194809836787739883947949914924249178952815652357949048265175033148028353624062,671103750853168205780340249287526077299603631029884821740094989343738666067059413738149272036264018735409131270813695]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 332420869292278502200941839551703979479736298424446471829282964483447618943755935344664229429422592093342997354360590362508553824105412542909609256763017109056579093716823322669534825856606515598721078651790707625388915876503038035917056904989268410185812276369402838184848212488161205563777011854217324370970906545907426497302997581558499733581110767722101216215815792328139058362687232409409239783685644348152062049616937660050931346327222322048120016777124865053520678887806871163279342015682575529183862228125884529955020675550246448352257182871231968827682198549889004375210001440485115763470825370545248526915513172591439175129232294717544246618733912923029966480335029775948224366381114682199285444180501222391870603639058528445366016280771352072192942398862538050106646298209868358607995441467312249833629148349318729623683918517329636903967143551169149323054423928867301383382736981078702376002718513524441427079151264560020162080437749696104037527831874374107942077075957840419317878996342776826791021294851790913014383941151026190624194697729520859063179545873580512350247520488519664700065987517532858778775146799909561560616670751789367216619543943480303529971046937088092050330305109969899801442774162038760622937733015022687059225298696116194503821333397983477538744280152873040371296183459187899668506683864349553606624858440792459100009124580893944710706914689047060550577051487016433793582505843231191207332261692521925400552995703059302466707393121338951530430209072846558126760057734079678722621890445091579127982250075538241864024764921908810594991983358503186685894379858326732453024852194804436068627101991912123222656699046406773482787231914243707639806981258079982131212299118826459541522492463226746619793947848006630589158237070113623718908857754886660644930932025835736946165994978844618399602813867874112743280537491314333438071946852404182453393741781499236358482572252438009091946669469998111057184899931450556520021612138621469526518926880132806301853819888413549748007703964525930630445093336042287158208139290889906189861516155880144011007873277115301736018740678921762800735390893210308773390887587939231177405465721607756156429182151182770499984405501821524765989917335765058773026909581957150833453340761746103988954360658069442896056632621075100692628653357980635436284804275486577573754693955122028954256267236301240422829115694767116537079912772189742922464942416532318177741763419879285538390678416305830653246942379829403911344288256571047898925709010510248897128785395959874571408230840946958338030187001044502022890978936939555571074089835027880152639694866546268536818138580799151004858512836733433358608773513263433726789378295944489727241630569202194055035189180346464161135457066513773364534234991890476423306698387066462702550681831793559856087981523023389454505330881383521005323953442776218930764668948954332527738394991935035663335793915315032377772441577111208404143327647817832743675887812034287666458672745048442879966971481959378152404649246948956849637154171353639568299375563393010872795932788626133258617999883244466348508859414043474751630274900241562453703930874140029703625504962742808538005487017997420457531919070336882178725862609927281212954799012181)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [13384332785131797629408170396227367420544836766547983756017200978855688536946208887720468679866563,13384332785131797629381935146676179552527757496163575486179320824467845854408270495138021118163140,38332820804573171945699947339583455907483248057838552128250872435688039268600532736021237735591801334424083216730,81921844586565923737435838174156119516442523220429188062622896518323567920305327921485321351324686055004893722971,13384332785131797629381936030153654872721142767344765309029380019519392237203649513642900699855214,109644454175799686179896812721571262894308393891975231217267110052300499330253929823345673773504379345,109644454175799686179896812721571262894310201819892625513557866990350701702114652233065879127428545018,898207368608171401039936862534055772627999893910083649152898022583751585374375214738419902969708533627391]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 23841033451233099637655700933522658451211008681526804137555956774531925173457881063892827121211208986826287897094157447805640724866046465479641827290926641308906989413650094938181853951261458814656761158863976327425341969218465677070479128610084621413452373209849451631864864462099321010574823789660933694588455106890146167155426668051501925882710163712443412675965140649691278360290961491866569958227457878437085988054199572669025583116519855657771262823024969211667316863309095072230523565253373744546475470951670848434471415491588605162364322786833461364639451031600515895258046410780446569470093735475405214734306498843259774453034660377728805433364911315787443120659367860233200307704502821753107233728223043984676930765520976858398808426290895391310197458127161439837467715694520418059866177580644567076208781711153416790582657523863052536305019696535109151616268374219009082667193405462084938143344940837460668356444966878743968491487580506907829309724533652056261517910314435495964128558323457635407675184777661935550648428658068052791309424182374237322221533795577899153463726888040695115311616055194437022933740644644833271656447857238388731486236058080338573348207531019837108321296234215902598322822013325382328401417519888307320532268773246170987697975356295068655134412326021843838369088718216186704272142749056830382986566127708362306308267339307198058179431687453699442951265066479127830638419524596180849203779810140994139063206256651322084341668421657616337956634600838597133628492144771187700244750225945187067107270785083276394865513814516281199212405868897297836884619137944803328585907749534431629751452414636389337175315172938286798078393429539300556994558818033265484744719326059432585164722844648189193798491402528939406812575448994367944613192948474005280231325800398468038038305732703167172588535353990110411250847193777258840113735517767970083049171907533385332120250580452760089722238975789269901296188010730698978978164337347893013565414893547202693488626265815070003478250920278081300323051499456622949747473738856672750779659345282421185472666561939998767637934735058817525583240041680776254768537633100928268785404026496704837987978051570148883374030082500487128520835777506163711162469238799091601397717355281299084965640937920219656507339970153414487020068626558402038001111589098185594078567991541012467582810578932349556558422426105135075524173321945368778849126182470134194484905875460007371918161890604414957821317993694849558133405994459948610648545169408477895881332057550305959359727519087160928407867767461495155869990390209176864971723353969598006641455480601432135124741594641635509666923138730278066376494690737278397520138520619502015596069602889448627024048767023998259022174218310388232137280506263845415086716549865318086526654749753)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [571203541823821841861306836300841806940484763053634034452818215709443241059936124610331067463672262671032,842213750053705923921778632800900678677124997206806483132020532868557300538798697188274482445633772960451,55317554208903940931781574841185442164834531843067684965251654409995815508951737727364714183630365200168872164125,4679299414620748528527825602976496082456451178935370010237486823091759036745577399139344157497371953165613921,63885037550862884547216108686659631462492160940555359112940571108970608760408413504314598725355581905418980539237,2308629782568754283409138409910422914480998,11374746778115891612224520960360804148020362133,571203542291081248577120097603627624097141420273292121241928453938130261572684491822298438341539443882917,38332820804573171945699947339583455919244044715616011211089520591378162343136779690281339984063160679215797484454,38332820804573172780110627448071178693177987281202997338800203875093706775078221354254195263754234566752419822503,38332820804573172780110627448071178688654527376745954172251966431575370642239991556836224439705412484762519583656,38332820804573172780110627448071178693177987281206289151383868416673154484424382225845461996586998617875534691241,4679299414620748528527825602976496083892095302199220118541201244064717082902195488593778848724218315337218986,38332820804573171945699947339583455919244044715616011211089520591378162343136779690281339984063160683614917737387,38332820804573171945699947339583455919244044715616011211089520591378296163958139998481350995955442739699691666348,38332820804573171945712171545584385410759871870486686955612966659562882543732120364477388760181768286942936546221,38332820804573171945699947339583455919244044715616011211089520591012786933804053960730412730959843950374634503086,571203542291081248575723730226783772804912917998643730801987019031554422505406670642275576879203792042927,38332820835933700899997061185337114254477367965018713387459267297013275322093320504623472497293615283845480954800,571203541823821854294994860229768889420076965708600599521687463902335990276240373103583801672362413374385,315254382391960406871012472176279640732469568078636170567115151384325956204158653123750278719206639735601764977720242,38332820804573172780110627448071178688654527417185873168494522902741407158905195891553747715879051165839428533171,38332820804573172780208408656319335350505951856299674312345022100375656682032657099936528354033902735525756910516,21073691100040983135458043091511443127783781004330545746636651965949607358567907735704235276884446533439807484415280976870325,571203541823821853797671638644989166348712607725064242639545090372882868064130843677072492752927199443894,4337686864567135335119092201536044058034389588355382684629710964949200968524762247269829991311293592169813965562429160375,4679299414620748528529317815623089398752034394692268162513407436586947708725433629283407607542826497640348600,4679299414620748630396534259789781358557361795714986103186971261224623427356920078094826847390010432601308089,4679299414620748528527825602976496083892095302199220118541201244020115592505296551114810341546357926605732794,38332820804573173214084849399767573212049547743175764090588261377627339445753317237637308861850854109150347115451,38332820804573172780208413630037366671429247430077882712224534949974472126603003642960280018103087905123153853372,69726994851540753273160669599763475870654446811398081322605136173739442278465614921724929121468922813,4679299414620748528527825602976496083892095302199220118541201244020115592505296551114810341546342530758589374,1414231470010660731663747391534380991306176380825402005561340883634333571641735543842629874441987336959698599311842827919956904098751,172635677582321656223684258889285739789818203970343232226114351101025232076329428765651063460662508389688391787130011055185574848,172635677491535733845672289005661742102804733987475830756447452888603736173665171347971823254486438905969388583761432748518128577,4679299414620748626310526063779751250176473523301948545500238615745079611637807163033162951531061900839336898,38332820804573172746809166788339101480048516349139509983745146317828965916602498292322092563114234100942773533635,312758719854154715055401731088431783499112931537430112389415649219444548032444631170576324796489438085238998158267561709706263492,571203541823821841861306836300841807115734289819240737131726825014564542672660135347412838211590480313285,4679299414620748528528820492386684135569743036150109009383571127571200515678001584677542546043783611206974406,38332820804573172746809166788339101480048516349147736903929985750918387434279500416911030296616279331712203340743,38332820804573172780110627448071178693177987281202997137932948342719922332332959811608869948478860343903315409864,4679299414620748630393550320371322639256609669636410031232975368606475823690295754143139390153731431372798921,69726994851540753273160669599763408465847046903343237713565313288564348607257948930185396003799153610,523346227616668750210861156775753305487427550931241069902162412117540570131033436292452630418986372869834856391097291,38332820804573171945699947339583455919244044715616011211089520591378162343134785442560236329781886184758307830732,4679299414620748622241427829142100001045583858011914867880947815736898962670262754392396880870626369543977942,291111202716540205128312136386322283673374295804334311274837688388708718825818790235503068780760456399386982186406022745522551773,4337686864567337169720907588540435926379153661219521286608772537995483874053057202308481527207408792312503641920126434275,575684125734547222866839368790100213053059905759149448536174264761353523940933193147541868219979396135924,3550907604837530374201468035472747194874139570622591000778146512878920998716353619307305649241326987465769045043909344252,575684125734547222866839368790100213053059905759149448536174220159863126879686910076105322923256384175103]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 16464542450566497685537075579944063049156209869394895271073020510919551980804451398355010022567959537943553623022547357083552498745745797265343373554639639884162727222250189961950557279108176869894706268218543081708954362633748944506155154527760308411866382141678621653595314673715783618541212053606614696813232729804491242138414930326940200299904638950607480346187447015980326440469303676309688764162193387257794761743067197321975626123416087568155621742776950559894286604797289570022106877508615686887187892273587057812397474788612502045201433404398878549136039422792542481068018082006581038577775639267924707900779729332443264691572344308355664920472258226420156541706643394346884516425680172965007655751495848262733695665650478027323265066544099153654470838872286854746860970066634497793739860702337820624353135892130732407272352725598966965081991631057196295784347477964052753948727754977836411560871974224696052846533634890260774701348608764592370797658983037409023083108711461337283859169573916970205881140385827428554618198107225070029181623387165202067109966635584647327132380069191974439806130730152099661062625729297028724934540368412724296991088605412323018462190105436443053577593078168353791040066935726641867950964919198922541881739219459791715885395267334890308527650917725012705445456696215191627672931157614409505510973523372269607401661239563848150291612728981063205314915234207057421533901463651789430381099719780261693097036504502257109395357922119555206447558453142519026846550753283787999242367414131509457125808066129625839134168127547772169089922802774682250153118890826762534783424905806622250456814146897620645845216262280141116286602468615079814505819582362077460712163168088185583734881609154340354747148717143468500754006473457728411367755039514661215003890004993429029500755669083579649013426412231554383619071837080954843292555883068878840791999077852978567260459086234846729805134381702530531709985345654983189884912855686800346278348780509286482544953640896161718215542373550788146783811752652050307194765347546945325032329967102643614053811588306388710122888409685228770556325685084129888961061011007847331308632426254469794174733733258446827541301136599289650323916376794462952098074232916312815127715632410363191078624811499722670527504203787939485389735089661784180481655490137519089824629658635894686152733880050587718636945082375335422681582487298626645254635163691383195994440250471464794528955736084129869049768236944406301345958396121728993049101983517522489213842222750122626049836060207874996997054035127540415421239938407450724187383013089941619368177062219662264971594902291667430348356918029521759365110762773791385847713357352835357335811143083493333965524773956759703396119191105946491796699000749514018033887409602908134652653120779961130168663737051408136652485875693603946667227320651106111840960995024721047628721215029945384116155308322936653244024094686175926839849291613782685003043958955404861396508742073252328329096265250745878749)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [38332820804573172780110627448071178688654527417189165182092568535660203211134552268301906545247538366144632175617,4679299418448537588332328980172672229455974477641899926762339772827021999008351118594968821311484802757671939,8511596051213470895593589356693551733033809795473396835503098375462722224714161634140502007856186,15453570212750448207495276445732738641345055602422497368458050790189348421424285616144073504177211,4679299414620748528527825602976496082456451178935370353537448469228549452479910187645847487628828532099103805,247185130798559841844817578374894619634589692532799584904162524660210355751089267049348158,38332820804573171945699947339583455919244044715616011211089520591378162343136115076283447526126708786680505154639,38332820804573171945699947339583455919244044715616011211089520589916526765219744572242316896373088608703083560016,69726994900431110071190833127068635681607360422129379425772095225522990385665475200270517014685138001,2572472058110471630155507988177431088560254157527235885019113338599323001293598257231011475078445437117302942383621651539,568904797281274504812975885376919584817378211878772393410913182528552248505910110564324301756996365135220448579140692,362233777308136082735086428895001853014,38332820804573172780110626950747942278867885194397176335567798491449098767279501836638983597060578448373820013655,4679299414620748528528820492386679612109879012444121341673306980436150361007993165306514448045813964533251162,38332820804573171945699947339583455907483248057838551123865527975190181435716418830106396208856529465045057387611,314022468287942000014282252334661446573321313646113486489609696470650774496942011828027440032269460227164761625836637,5013510074847693442567828690756547043679810949752383646746688995896793911787567234576481340232883732688470439978502044783,1113222863857220233401111183349583272069984690572244782411835627505594789310864158207274039737883893546280,22313211418729000686201294239256841862168592593624121344429484322440387456882171356854405361589251757082141971131447554194733,26287042835661618311978394444741934,1125549915421391226243359989013893581877962308711464276,69726994851540753758827892656195676195715335897925976572713121623194950755353487297765195843201252694,1113222863857220233399229148749682436329844102372199076854918991066821138766353988452434088417626744274269,28559851261624356414425208422186336,41070926710920819797221099252304247749444859942724785732790565288447571862965059758639717884595396254481388142494130311904694,189560941638927597540778310328703402152502186907541596157416105455253691506723018933881136822153720330494093017293590437963087288,3111296236933546772962604559854872768574831289405163990567950622769534320693727639018920348072574284743144392594376707976687335357951]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 39287962946183024624485396011836123623161407265945904995376612088494366569677835216601352300125741370202522725400461514494078218111240011447121707413303946339916192547106503308510104815194873915959752123729639158684344533902893577110024945750503520785220154082757355732620587412718809018613207886339558419766850660240249670715675436559647466789410167056124858772226807405150391218544563193050403446826272722071107073527428088171400787568479349591684237497728922325242413569434440042775498838361400657199854139683045141085211749456599865850405886555068941434747973839256362021733540591918882121795800689892203625205445203984686382796975914245298994332383721620958931866915707940050245560148583592569357048884675593325595157187100088512739791103915364617748274479692761672565045318084125436411917676736706811006436165637348300471852812874833904993370687463769078538069846065784776166344754728703674263823877711770419973935747858524989361455362090851568695182266844404820407071866014225714723796020062254095729096655013382817592636765090167066965417739895841376248786640159561587736468203336292424224265286312593033162646965174212502491459766305210668825988943198028436876929192814388282433799065064280731723577330476039175492462329806386965155765120005019478618307879708480011339385195893459272719559306334596419210030712093202499303962481241259520791922111792097277044688679382741672302948746836396059376322702915220829998585126151251312820670032703127727044731081715421810641971557879081898038790293897879967883839963519530398612754624751996283557539520681855885027687789881211520039599449903679324076462524441635533426293497893027786625613367485725262890199587254659206737320370153460494303759715079523994408851878378274749342439673446127010681617006453919649144571203814255717599698099566003263784303845515932163466697332472995903936770982425700540282132732699771271705376153838643054994773167776312481862334665746332853194185887677884061732099263381447782083641220772771578113535754953520923339993363460576462207995189819416417622325063192672056373760842360173852188552166341524884788389668000452538002771506220476866994540706632427705544569123779542350062268718894790269830171923937320197367282725616824954629131066489601512644524217043906305415510661193865957245873042508391215408061689698958722709098288498780882807084255019701278288441591667646048636060974034097754970026276435220624263100544496626582872397076741764666485883163163507612518808951011729624834325633521264296135071138190240494807484812778884856101602129444080333959951315054431240313690053230260482962033514131017125597324826465322765474980257021431016460368977533148441626741211005163213272885435542446342197940177381732218112612904699046917113690162781484220142962601667105815717122322615195031710059667078643108719291346188322803317792306314578911184696958611943376)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [135891462873195829272366839446982719278545422652856332623891478401711564790814695856010020558792146491,38332820804573172746735829514483722241445671102904374235489827861297042944999195004605780965034265599775776817012,571203541823821841861306836300841806940484763053634034452818215709443240573138481036252721510676560985984,135891462873198813394214354301855341823615073168520784911163796785870284291752871480499076845474529194,336450965775583679950535811929593611200911656888451507041334258365452876057626448674227989268154552785076664101051028577622015930,666178500078632337081522156058256045125652473294806103598878671656837473134789316903191701680572788409975578225131451,135891462873195829272366839446982719278545422652856332623891478401711970468741508348659918684890972111,233962301564954213651187057964654051280,38332820804573171945699947339583455907483579368626439166321295561075312130772945166034049393529627112363920572371,17263833933490674311278104184731642071890288492706121424831825463394880790631520454788080185947933991184401048039977851452649657432391640,135891462873195829272366839446982719278545422652856332623891478401712294987295166775386701840911548407,5013510074847693442561266003990078139318795834074501347608126554634312551641693349818084775489073153305439401722834436093,3268474024421774747207851876034917771119327996817575821838755861039453506242586300207028665956790853994910638448280977407]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 47964759364273189630450958984175205668415537784779836269823775855300934086053025262868126782605338584411376880886451018639927311805867767064929721101060210225744283617740896532937753878767929652988524858197069175715904274088055778262433965671507344422270248615672648998998860670977827229352895827679692117858804674132050942727674983982406576607529804632780026034192189334416254968137954032353098980590719335242180941585874459943957958661103223563751627457972576064921968076654205714370386895747940369913599499522673535313501393029030185177329778777486098809967318102992848307493188610538673505706652078271971610380690094862489580714023965015163989831241246027293840230358884233545190631012463092660043179939870607983614801278621604667471363131127261367043926688190188837937999870898437721088392345705958834890259629897664574656229729275848538340600000963614557886817827873792430000929425784083280674786015971241449150000858834031181281910499228658365809684258183905023426340577438469318158067866476366844549173443641099066190834862076387501683696113560630544858420954188101419269302410946305459542024561598331028722714659028489795084831671531826588716976962801868311972344306180226518595343318250666450947595682888709388917211632181835622396128053245611723298820460639112847317635635885849463623009661731261120886710911688421378998779503572498658392780530691233371431292747412537164073608472290856257573374574359119463068401912998738121180575603437301456309310803258657517913206794422985634212501303139098261558661202673350062082779784642960773090053076350368435041916778039185091312701273139854531152344890108315176449629853690013366511141801643888361400293947146816925877235285229731635181824060596135805815294475160875202186384448236143676117052553918658729185406179751208876129765178351038873110526707744551314759919393722247313454294541872578420836076024367495534390003866639283382887633291298449782185106894380752169937833345046796628489483172227033164304658894986563374757837809828697670198660128270520654275546550560914880374730820324648993677157895320407818262399154342499587976032651404393335483416117826692385127101716291219955600450345663800344382841944090327486591722791019000799917550357788846658172083825540700977613755590787766361962036886810180789186397062005129523560165759609438027612822858981594304431809758667170126929439990703350941487352925339169468321896294386675133760347636074418051576861187226327731947741578415829110734124723656624077892674024259402561956393762583529411080489567582680935216653641707696349200495784756014196645837895463767556066711197122566846010120210257380121627333904001351016852796352907918240283948679984620287625172443732157154446720106051993974990068015542780417286240663389564273516004642853544667220260800299778312892)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [38332820804573171945699947339583455919244044715616011211089520591012786933803389346732520273023392053441564098684,86383317097998951235527954462161175635308213525478500482695295,28097451145645028742694036800997262378317309823154397616485283778133915491306283929914113284866457339852802854565360554852489,4679299414620748528527825602976496083892095302199220118541201244064717082903818130889343960330257726756208780,571203541823821841861306836300841806940484763053634034452818215709443241303305226766974950965638775029901,233962301564951795799764016896077217935,4679299414620748528527825602976496083892095302199220118541201244020115592506756904419359700072644994522005650,38332820835930419923618439005695977364907386919691587505285830444550326127966517369451152610045208391347368738963,69726994908581740775139880730679590774238825516386973709035457231227645247455835331660009567024169244,312758719854154715957297131323958885225409888889961922474399565434842704625119392877231579382174026821549846809056542909498769803,312758719854158408993482643070857934667272454049447801774945914330011741935813384551413873487249496227669157290653323890283102606,14185327923602988850189588934440184642751675153466027396928508009694960700497765142623919487959482,571203542291126067348460527883830659437988189859997681338399052395965881754770938778470143075913400697275,573444380992426457156681752602993877617576492165479913148214564454793084702488841184459255183146834051516,4697656369089957573695678950342784861806041064343261455716234381457180431005696293597541452529555346253005245,573444380992426462627419782164972267722208974998511708510843150088048251310152519211793280362298699006398,4697656369089957573698165748768613540557930158397286013270530577578556795028594668415825229060997795870261695,573444380992426458151510654499509235086290478586873527748807646861549964152741054820754629160445637935552,38332820835932880847861482423600315578957665137672589405017688624120155343449358818715416828713264498902734848449,573444380992426459643480363706252414789915486117586667908106245303961946667368657852836298287098445808066,69726994908581740775139880730679590774238825516386973709035457231227645247455835331660009567024169411,69726994908579253976706650405577818467422950965447457851051219664279624636113075292638345697108804036,4679299418448837994123716116058381901719345800015857709200781870889186631823312798260973585268048985218728389,571203542291081248576330888367970614956904216425649990031668436931908112217400701770085252000533081866694,571203542291126067348460527883830659437988189859997681338399052395965881754770938778470143075913400697287,69726994908581740775139902442800656129442958519118795398515126758725696811466576170219545452521570760,21073691100040983135458043091511443121318214665762828523370072933326106525045694619415371387651287405819766561562042724106700,11585384212481979188521294394324400130182903126137258917396438215419017557795084094385505758826919127853076902647321165973617141577007574,291097237868839543804921682488939506212475319100161431042138187272731920257540580956584454940625588529419961795088447260288205272,94907467468649665661844196013304205495619314575064443838444670777272813535948006527175170593685906000950262720139663538810347892959558615517,4679299414620748626315499781811072173582475234831675673387105436930453559632320562317970413154066355584090593,38332820826971440955009077443606295818335581212762508323929213307906616866995147841615562391109158583475460227554,571203541823821853797671638644989166281307801329639591016770536663861934646197829368718173244992457392612,529502791084886744834923260528886295827714136912615788392919591063873978711251234026960636917110408497252564302152167,536890666751209731333437288667172960910213834220796540121286386422412535179311984451056469328078281932699898942177773,35038538806860524230555536164419897633352283437619525387048261142129816561497537174833557904582372220969896320356298445144558,30505942510100885079628685863862767,69726994908579253976721462745638889916691909158576272722097922311925219684179910285212031781710184944,69726994908579253976602891646259878132578172469927376304456173847627603746603505719187928736958890481,38332820835933700899997061183880038474751462571919169523831183826795739265050344251221164883402129370570031219186,7890206442547669821783085308121942028362999994107874176713305819185430049942533057017056502188601993691513331,69726994851540754366060144397658647744276305987196691011507590974952559538139713679384733203352895988,373681637937861563309422951064352255643218907120212402070570901379170391550379125385890143116665704756182873643150279359133237750,36672904358092898409111822608220663,38332820831453391196619656150325600671293969352565935373829445593219608964385878302387007752316627843932508766712,1158592381461456895897839672116929247952742269890982008781226509135418157943761565160346215177851439481616890489032963122822448709273946159170046,314022468031063424579173968605867670794102768089813410806706454200640458981535723466308692830029794608191097696010751]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 135795924885253255839087159394948783843995069069325123223992274859278707246181978163848837491108636316451889019693145183394347219344902803537525136001669108539998489094217187447936510054957527526136301133279831916407837368117286527969597155781043587841299164601654275473099173297291250122249987033354674048714188792542882868156489491541314894835584752418226394160596790900104279141486580935061871020941771354205891077971387035645627262457488962114175152440541169787998968668559574993002243594930332194248755598078501517821777500768088641961523619041971948123298928937631785064715133765898397783537675363485473716801013856177487328162170738974580088986356664717654473248660539238363580664749124137193650786053783224463941213681848532834727389033879564215974377652200849104855519707072802310716339806695590696435654130278671216704748424967286700808464553056640804667237208070625926491035522844511327042173840380521778819366963611621424500928238720827782771310723624182516807707632410651749413983831173567627880019476981476339370607373484450582116696582378751794992253827776809166833460425210916406526787444176947208481966635030035609494723233564590681910579074561298958404358901576420588158306791623660598735670962514909878915017263508380000391286588217285363153658615552258302416142683285423201874217096145866856839755988017740900955571064198921280682445277856689313592211584858046183353703002889784399141960348650773070524862610575414210593693282304616962051429003358064373608332004634263653503384706378200363007930431357168308291437276898159269062425239834689927141665973282116340522305882838827297567747613031016146960854695784331727584874263500325867615357978880218215300624015386266215683322973208550034311350376015210031461662521584018670752838579408481014597001386284312855480479637295151294864522692728993726969076721712977883680967569179158749606180517307505435034628668036946348400675563449137088654552493878132376664274136746436797019683559585246909775040097603538565990703453751890298306983177394451510902157243849611759102908134594891734032542009045600838753876925726425832708659001099865132368877848317509112673156435315726041802052268739324697476796390802239532960115386104083032864675617826117343674483057710577065209384419391712668217958944677049336031656739099655924650556330633343572764591327065843622207792491012065267096362920158841855334727182236302749096016548524340852597418672052931234112848504587329371627239265848023839436493986852356004604084807516804834319969707176371844583245120973121329403839631286614076863638678684343997012674948164001639249980222282749637559053488596595846854090752777887338039634757728100757536787040564237571258809855166795894632681254523818395996299526893390309980977812974439235016145757242053537541734387723396129981577011360631967805995023969271466814512501091909349429975423196547057534301523453965005803598862607373147504048682110304590446290040267590671259271397378099400)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [379773929746221412131907309438184635521845053914425005511668102536940407214893024962494486293573504665941580843411168476124004961,4679299414620748569273518604967684154075899855740024951701230020774756462260270832786102147896298099269812881,233962301555048275485264786507111645920,172635677582321656223684205132677730560310140047386954840380756861750670347199186863210314644044459353325890636420591933611688673,8511596051213470725144920122272612471207079917723655352649369932211921995135324762941801455797011,4679299418448537588332328919464269347401941016345028143235459692932273081039499949098723338497242631036322580,52175932003983768052218356496522965132064012663444411069958076752097053680162294835027167941269735690855756184044514288661556648460720763512074113499929,1552867664385147857097757615409132535666454601024999211198492699011508457199559321760663065812312405086947856977034705819504681796378,4679299414620748528527825602976496083892095302199220118541201243886294771144988351103798449390396031644058396,4679299418448537588332328919464269347401941016344224527087771232230601962059367044412075828986240286763107235,21073691117279812518846465729507102706696325409993776656647905869503068960795083463506334341579592404957658978654066384684031]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 903820048816093803364568493215127502216395898093287980745992949635252252625177918591521078145068871672862735224276736391570273767956831620230148701435087634314427221144804784283745685179147914087913526762562775797980101034391320078548898810696444821709248940939136409314078989526416062983975628973604049859767109841805463658830933922229896885669363252674896256501403903824383850163752049347303115740695429722589749711807089770535577740778244560113408575418117606691847893524937683955981947260339804657546983373043216420835517132075087871434031516408245422984618289291169752223893533064707595844074051913878454013900860134155627001171989984487707772036883042630080122390605492050072901476985789442709315492552200698449215455209505742142197980489131840905459364251918655769594014098568548038395543893532236913206271898596946452551640895801367447110082218220916058963728446904516303726893195278925361432568920442963657374936121459976200222767197783227597206164762238128890378946297250677804471907898294959869851721280292278308644941922902136152366346049388514231322378806770642466990282029730420949218687034481498467100656276756773786844981333459254325285831893132835637686491086980754476585808831429451569159452577505310333128015335843719458107940045772190660157896286737452302550730337224731476652063086089262392485367032994450268996664660798100563404662648502043340606823012274050894874728278878836522374785854170986959947017544089712189664581225311617400988563322676308829458309778970363440092190673455405598272040195746858127907565454769117167687371153892013228421715597322082123256448425598336752532978274611062343197539699889920739560356786765774962467885573279857102830465800977733323129395726296415514349962505123737453534859571756374039196553877123142503719596454214684845868095972545114685783374136378763689761236139183958413153797770644932759079254142688703858825534872552213206688044539582088218713884319700307219214505454910647697435275184834785487036019023768551483661437874350931203030930595563445622677989518352030960030563471719105891930877491455854733190318590014366666490295169313425805432264199364890786075193581513792661592237855952661198264730795781759809319783683771728460056525188620096973229417853299420182132318776181759391925916956292761484703145484562168980867025584216596560804445802663901896071026989930385851522236973624751987418085110803962934028138034542991543530796893127137307194662638185903240264028704553126317107143037539904757617320157354626403954180184918638920667381464842234110767306577728474603635352431693086328449611425526703494557675008552112006437994021491102445038170640174560685076423823073141326211850746533413812154760266775474147076744392433643563639735752414759166164848505965576525382885213096048721725534423470017670750336977509420672)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [571203541823821841861428282762045851087616904840745986890765975173766332100934570995920133731568819750028,52912646604143535706422746710073161048803268557110475173753330186168382574504982562091928525229899326121033450707,8511596058176178463931735310357559034596840991785750519274149892364976019309345967283244340724953,4679299414620748528527825602976496083892095302199220118541201244064717082902438927036296384773335043581002971,65538411529135663139678823520428849371818659413236085952813767017626627742929595485282442207191322390550726952156,34401264526974030852446775298770141,34400779250851853524535127854826718,4679299414620748528527825602976496083892095302199220118541201244064717082902357797397881778091639253502117089,536890667246717428921452093590432941301780273527705364698210457447771454870593564509788959496196204725753649112925410,379282642461101435590131489431715677898135755745417275962219206059948201104596956568182422813339685818321133300204771,536890667246679352440248926353425086759967718061112274054835715636609185864277517900270040978243926323845733183243492,28559851256788653135971104265880805,3723869935315049448196860069094,536890667246715189176710017640010554311956603295298722390149985825469770032653601899435085506906396545267273708979431,6972925703717403010534499394327945022516460398013121574211203917282980881867151868173906017798067986385454312,454392716772978411588538381102120630145744987507270297900989970443935649234751065001981620464782188467524632934728937,2723780690762817466577306425690532453878002025588882000052427285454148859482686933209766279490875458628191138793367127274,153389468561443567789423747904292041659847413717838734094631700698678422194613823042494705455780185325,314022468287942000014515904435218964796393000363329427877072788943327991583883136616418378850096476938292740218799342,36031625726179872870135412905519642027932341029913266896657439130870804414627876699153150751967661927520031672508078891320559,1414231471250241600161290819619677750266467666764802113938184874912766445687599151474814943031586185487272917023787112321763839689969,2572472058110471574152593150819267959145289876191751528731698356118909487920617018971602952594151294655733222846928897266,433460400981143844507015141048919335311784615444060598237948675268869442811237911912990195679485976656143001774572787,4679299414620748630384598077157126304767398361418380267277743943673372149859072324106213395717779818750788853,571203541823821841861306836300841806940484763053634034452818617160975752083045628856249630780734528668919,36030122771126659114478179541828469180766669157810854155662530137567224382361426492914608355655467962930594254163150804993272,38332820804573171945699947339583455907483248057838551123865527975190181435716418830106396208856655587824856319226,571203541823821841861306836300841806940484763053634034452818215709443241059916311523154905878271759598846,568904797281249866800526101102109933254848115808741810915215942860808949715220700765748978659813991538250177912620287,571203542224331653704409532320137033678944219548747091968236306449203816413005230830213018095034927531264,571203542291130138933614585752744659157026014663869732554477784651463993942605274706137333603598162052353,36835133924359249272897684514325763,4679299414620748630384597895002262218669339089386031527046837603246654940926662753319558685768256327912637702,38332820804573172780151371648860523282505225585480388148537062404945220687558382287212615651825487790249575826695,4496472678215778937246222435593,35038538817942639123435815784273049950726894236978470993684787572799415177409081179956719449329976916486911076207206678512906,312758719854154715055401731081869697560486282603942099826135191203902547216727084910300629786463933142377333999769730018567111950,82372764762458499717231360660357487982547174293134595060179377584791202916827080437458124157868193447816965768463,4679299414620748675214311196447464649771957793270508474624903743384370310946339574439094292901445433164940560,7890206442547669821783085308121941122191271194453268827535050752860911103092643219177692197458367250631345425,312758719854158408993482643064295915486393794114346532555906120064995834431600714447405724606788899533950726752635348628839449874,4679299416808099544759991676728591941272193509792462775892459785321813770151549088200181463836590601402434835,777481973230596900764381196910115425650150029170607252197200243025510862792107326159591438571863186943160606549302311599874291722930633585050900,38332820831453391196619652171557487836289725689878570276535407748725783004356228817899772014044388037529243338005,1408540054192066705829605620514869960966544150832949960441580297732144363971864159394259735637093767575580576464119406179422817056593751843128606,172635677602495483396274881189188863731392567475811611408429759776533137851582573981568326537156210392054945406074013037430424870,38332820804573171945728467833395024243265267227794994628579771861739180255892111413970555342471386983761973462317,52912646604143535706422746710073161048803268557108829267412407174429944963648434841738272962732754785250886927666,94907467385465509591362917428835525240633050947711316474535136576732284371654292372698896660293526482116606487798689180299583375675767244083,571203541823821841861428282762045851087616904840745986890766555004043157304566246919434637466182195725626,14185327923602138910280068286489761595503771692047320274980241489922284897867545703898968030823741,4679299414620748565199446713036765780069069381749150070645295233521918504450437591306384976888557865118319934,563979546506700556898523872060256220542316688707313497992405251224816171498157186215189192773509956957388771906667843,45615434318585263799323510759700409740449263246204513367329800532282389117117115700885427037402938910733972568920285490824551,4679299417628318566538699326378125236274435793580974019342850964286389207951687199883168365673911356703753593,529528192994876381141352133247568508546684135188161920705175814251919228695798600679350458538486357692363773986325884,1388510250747630467328992404779475148424573,52912646604147363495482556187107680142989632224373675712177898303089790233803604401314078246844225119780801201542,2308629782568823608051042810886903964124556,184783056765838300692244551509888681357,248586000563517894830925861709907969422,211367616681540250388628359942037783951,12282964469735078368147002079432504243435737976823426401751602075826355470009576707753675713529312,69726994851540752726785043661277107269748385609228545221012821573701844795143433168059325864957036008,69726994851540752180335307165630103386289643927445565961636334073168258249347165222647244158782260722,1764098900019499425946754412489248847545843,137331771887922745950719073525331748262441161292601894632159259098299083486922703151868502685992025317845795042267586905474347492506888947199]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 51748981869041903343830823165639891675061947879692490020705668869779647869675606445769667045059924899914793379659652166612114794101423235844971610345501821023009364877238913033604769309945693717010898844366913675475070231715866185474693216692518663514911021970816982466578083964455565575674541025043869004187638326813445961156166210743631063212088187007757568219972533337846767286571933890360512178574631319650202781586835188033467535974200177884992676917981301251861989252968608652252492003764924267175708401858067918771719620892009298965245014808084355766272045094823860415390895655951250802460614718392339869065339642015764930159593922745564143816780346707495644151498571689280399495690031255145132492842679730359047153748283476935533836779145139330614001608392578805142083433459197839093987800459312230027876784332976813553469748359261075464519981672667855124455218596848124769122446838328453457462193038705541414495957653559766572045121150375839665747662385766746899087466439078455628702844087620288213242188822008225615757416597087246408243814555277470433850906249292802797705620497608865199780624654836551567390757003682900752198312544786300925061449041759116992159794059662331433584768189468471064126689713725914543762373829492069256385437264524583429626802418334616057556257535838333794450184903529814592999549152597961423272498099792004986259238071093483097564151798241000765052168439431711418380911463468450568542012824190105291314512564795391739016254275641619921018090187471879087481861361661403038779277261790587986415870517744309964444112723063500577220134958863268962809517989066062490932591225769167804889642343014060297084196408668797885589852129658800301913062899399019835577897789838768404273171886025238959693058425003123834192713505339774240476736756840999462644386170951141570652424973520155608801434599323374088294893614047605847519255158986058921117443080759595371650739911401248547218356749546482976020700600380604333494498995420051859870289295528345138866329944746824534179451308865536303966350535890677018139907501894831871842306380327806241090594927769218513619453884931843143459651953356149390324287534323163618000512821163971875236613900048247713093570461104200672662476728057149692084854072066598932876713795474968708068068937989742740733934603040297316127683101859294817831368161355160275677048236609951662543095489338856995981486598899168668404950510432952397849147713978538096322394708068607401071441429743547844448399969491735387464675378047716321522513384287399417565105141050414257555142056440522476798393959803031099916204308447078504234184279170251369372843129611982527724608209820611334138499525463239793571622336760496171713200977624951070374363733429262405706941015709272513069942186989062099031613223366220455552374308878894747599033862408028415941513683216974411843719157207957211690750381270389989194963976421649147812183635143401877952190796791625424825538901437095101342314859263187776287896059189048959203363572875799360058939148056818027643731341872079284155796539936413959579328947135460237068685140465279979339477404278184826485794463256828423074585650706010437001931572523437389964767665732)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1039013189845394375627268957579584470186973272672974556112830848592046770893545121643713644134,790699620983636798933179633066770447278160911850625771269062605792976992692838543960070530481931581245040,571203541823821846337823077673182062753801813179928884148915330017237243933514530896201371413503694456438,4679299418448537588336805314259180483613607186443022620528401998189487854551211533148753480344167457170245572,8511596051213470725138587300491955982583973752749205485343113355489053315467739770174413461374928,69726994904505182023859803489912232234601377371308943665108061988577324417285147635214371494037669844,571203542257706451141280903091669887738790454517607982753775159400233715746528323290884046143134797776874,172635677622669310568296756145544558413773261890476153730341626135700598260356242837705465329958126413694339494025545031245481983]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 547551654040740390357900008726444805784081429058603305134828644269470369630194761534724898649962616365846372894771539785253993200457685888430979417602886534737904454356605948795302758505798720060540119875922750229182762773750049337732965903557455878123011391961885393561214612011113633106897918659824788985335760148825705796324222421399869751039987235336806083381772406467051798195679827719680947105371334437337938157193043457064603362718490039330986023624062344843523452259883071031249826247675846581757480915034252924231014126225305674814848606654205914187548737023471110187470844955933453349526473093470210263308885695937550683692911651945535458853709449621065214245664352794539216816976642267579633815217112771306114531242768090737875189480273910490383834755210689225989637160905144239531397262924534626878731394395225129192792791445609719685869554607488405870230043182213402731865852389393154302958324308739387427441950453706466031640709349190127374885672593211109684073919522599185668151659394913413521568744048635406749947446594241309530232540359512872898780752454869643737263052030402962751411834505132110088344491472756592297162838031650340024320302392784305063265594274466291697290448784506298239431437274314813720304015290666477989982674829963970271737818062674734143649525110341494387025720972244842793543080119822949052469577861304664103433082707270705158776409415076075177748954901778959202935887008556709888580162141338045802866763192831484254671820353421988332548049435525476101090272056953131171339313964192153139070261723818984460612431582341796641887958089898498022323642730772775616597779945134711828692708722982669362944208153269564182729178154352636656995435988622958407574637379821851868354495691930736641299890946989895524509026138648657615716530848357122725013014926496993386831905786829511432335578767355439631048459623460281397698300011632775577557051436787399263916695278088940171286988134590529137410697495772278604861640922420568504587496157667264765461858552365518779558838248863330577860494730855805970783277008546132282836794853571651087180011991250890990483351329526011979701098596863811440282427637890153385576367935189633038125584660780434141560662832361405708623209402458941218048578876517785001585959361849121547406493080866271477639846941194115266582832042025918810883370004163022655227812978579243771654720627300879779508065764252445563360251184438431257140606872386956352677096962196806487909414884438131998468368438751261770548721345568621551523326463844669041214236874636304646914226000813517640865805197570469806248279257706147591622639094434777865145600214244977862164210960825434024831602922074627371423463148572369495944061204728538085773275123845945900769632805843393168043532809373986078441633604438438834940708740)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [126832664776049118118563105173289119895870760824337705064483609198473501084046793476524386]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 355 s28 18432 (Replay.Compact.unpack 355 18432 74224625027404219896288847971972708878870620367332116675829384694111571594209185511878533361865194828135743622464961631192890830506265988301687317288553386515904806071133801031331399312758719922242889159043241601234592053120095319524119238846972313300271382700708956745787746490936271602876556160458138810813560242865105506722961966387800792409555436969388258424301682109479920963365890874987737134321082200695296899043976605594099491844403820424642578591836253900698745754968619000712574443371802531228916681341132488901808340977939235413270779515206366453318786923727833980713614452881979764063451486377087510644914843057796162994233108788828072476718100898503083012587684152343042282841973927993731399694249022416004157382186895863459512551522849440330056789435236398870555757798346804051616969293577157618557281926964377018207063575754278710883319795603057382352581119589365650734558780493052808278089651268019600115747626094949503013952907630732988469971205479887559194738931423160544303981287084274555777566475929943516158344076384696898012477199163003047613200747574721633701022011184624639998962377087777486722727810893438991953922210705802877976492023469835322028022952117563996399498016187866405574101233126315560549891789430951531389705659106578010878369392566908731518451927832685805356247798472970655449874762094609315623183492516305251029371510398733763105602908096331025521152310620586522384775226941583567049986541555783994801746528290282503588536723989498615195956044855158028013378958805955145758736738653293444482801419239877769402749756630317712781718148083997185145626182663975283096759857032040475215405053211203828449616523015825965580858207180231884483997394875086716178185091700007642599334786389473182002621929253228167445207218330177249816668146593631750186264364807388948068694983326353409463558760064762991813164969379640419203703160447716926880464173152856973459257761110552813143706810938232657920264141)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61514547649963748823140116623157146188987723305146690064237725517119435833352 := by
  have h := step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))))))) 18786
  rw [show get s29 18786 = 61514547649963748823140116623157146188987723305146690064237725517119435833352 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61514547649963748823140116623157146188987723305146690064237725517119435833352)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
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
    (b91 : f 91 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61514547649963748823140116623157146188987723305146690064237725517119435833352 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61514547649963748823140116623157146188987723305146690064237725517119435833352 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=73 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b38,b48,b49,b60,b61,b62,b65,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j10.mpr trivial)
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
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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

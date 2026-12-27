import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4276483) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 643768717489364360317315907589))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276485) (leaf 4309253)) (.fork (leaf 4374789) (.fork (leaf 8246941245443) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 648721082183211673325238550535))) (.fork (leaf 4309255) (.fork (leaf 13745036271623) (leaf 13745036271621))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 653673446877058986332691415044) (leaf 18143619719177)) (.fork (leaf 4227337) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 25839664226311) (leaf 43431850270727))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43433863553039)) (.fork (leaf 44535522664463) (.fork (leaf 79715733987337) (leaf 44532435656719)))) (.fork (.fork (leaf 79720028971017) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4374801) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260119) (leaf 48930482233365)) (.fork (leaf 48929945329673) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 66526426636313))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 28, 44, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4374809) (.fork (leaf 85214231765019) (leaf 698225385127853240133640929290))) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 51129505521691) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)))) (.fork (.fork (leaf 52229017165851) (leaf 18144022437905)) (.fork (leaf 18143888220177) (.fork (leaf 54428443107331) (leaf 54429248413699))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 56628540203047) (.fork (leaf 727958917284696616160911966214) (leaf 727958917284660587363893002246)))) (.fork (.fork (leaf 34638307647527) (.fork (leaf 4210983) (leaf 32438747504683))) (.fork (leaf 58827026571307) (.fork (leaf 95111044505643) (leaf 95110776053797))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (leaf 747749031476021552104815771662) (.fork (leaf 69826437963823) (leaf 4210991))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358447) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 62125695672337) (leaf 32439284441139)))) (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 757673105447744465411428859922) (.fork (leaf 31339772813363) (leaf 4210995))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64324987412501) (leaf 99513654485043)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)))) (.fork (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762606125262424593148619816980))) (.fork (leaf 66528305684533) (.fork (leaf 4227381) (leaf 4243765))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358453) (leaf 30239992635415)) (.fork (leaf 65424633258007) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 66528439902263) (leaf 4210999))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374839) (leaf 31339772813337)) (.fork (leaf 66524279136309) (.fork (leaf 66524279136281) (leaf 66524279119897)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 68723570860077) (leaf 33538661785629))) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 69823216705591))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 802244386511778662864833232900) (.fork (leaf 802244386511814693861076803650) (leaf 4227397))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342085) (leaf 807196751205625974773244248070)) (.fork (leaf 52232641437767) (.fork (leaf 4391239) (leaf 817101480593356629586108497930)))) (.fork (.fork (leaf 4211019) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879)) (.fork (leaf 69826438225999) (.fork (leaf 4211023) (leaf 62127843434513)))) (.fork (.fork (leaf 64327135158293) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062539150880236142612) (.fork (leaf 66528305946709) (leaf 65426781003799))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 58, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 51133398278171) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 68725718605909) (leaf 68725987057749))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68725718556701) (leaf 861672762837928402911926779932)) (.fork (leaf 861672761804897222335639683100) (.fork (leaf 861672762837928402911926845516) (leaf 4227421)))) (.fork (.fork (leaf 4342109) (leaf 69825364418639)) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 866625126424957557949212508190))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 15, 111] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211039) (leaf 4366867)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 57731273482311))) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4276583) (leaf 66528037642343))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528037642341) (leaf 891386950115555052973120356392)) (.fork (leaf 70926621089897) (.fork (leaf 4309353) (leaf 62129722712109)))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929871) (leaf 69826572574823))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 69826438324271) (leaf 69826438094895)))) (.fork (.fork (leaf 70927023743087) (.fork (leaf 70926084202601) (leaf 70926084153425))) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67627683438643) (leaf 68727597867123)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528305913909))) (.fork (leaf 68727329169461) (.fork (leaf 69827109511283) (leaf 66528440377399))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975260727) (leaf 70927023808631)) (.fork (leaf 66528440393833) (.fork (leaf 66528306077785) (leaf 66528306077753))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))) (.fork (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483)))) (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 137997233119347) (.fork (leaf 137997233119339) (leaf 137997233119323))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551)))) (.fork (.fork (leaf 4292989) (.fork (leaf 69827243728959) (leaf 945862961526514563876414799934))) (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 4260223))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292991) (leaf 4325759)) (.fork (leaf 4358527) (.fork (leaf 70927023841401) (leaf 70927023841393)))) (.fork (.fork (leaf 70927023841377) (.fork (leaf 70927023808625) (leaf 70926889590897))) (.fork (leaf 80823165411331) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 108311090339971))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 4571525) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4571527))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888))) (.fork (leaf 128106594902153) (.fork (leaf 4456841) (leaf 85221614641283))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 113811198713999) (leaf 113811198697607))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823)) (.fork (leaf 4456847) (.fork (leaf 79724190703633) (leaf 114909770817673)))) (.fork (.fork (leaf 88520417943569) (.fork (leaf 97317584773137) (leaf 990414902064898750246649168008))) (.fork (leaf 123709085196433) (.fork (leaf 4424081) (leaf 4506001))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (leaf 117110136283269)) (.fork (leaf 1000319631452539333066965942292) (.fork (leaf 1000319631452557349114944307220) (leaf 1000319630567095617528907464724))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 66, 90, 106, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 90, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4522389)))) (.fork (.fork (leaf 4571541) (.fork (leaf 1005271996146404661023355322390) (leaf 1005262323854377006304043515926))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4522391))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 88521223397517))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4440477)) (.fork (leaf 88521357615255) (.fork (leaf 105014166282395) (leaf 122606352326811)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 123705863938193))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 123708011454497) (.fork (leaf 1030024147065341137164166103072) (leaf 141302345244833)))) (.fork (.fork (leaf 4424097) (leaf 4571553)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [96, 112, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 4456871))) (.fork (leaf 4555175) (.fork (leaf 128104447402149) (leaf 128105521160359))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 129204361732267) (.fork (leaf 95119232770093) (leaf 95119232573485)))) (.fork (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4489645)) (.fork (leaf 4571565) (.fork (leaf 105015105904807) (leaf 105015105872015))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131404458746023) (leaf 105015105871919)) (.fork (leaf 105015105675311) (.fork (leaf 131404458745903) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4489647))) (.fork (leaf 4571567) (.fork (leaf 97318524526761) (leaf 106114751783085))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 1074605100974805312646807699506) (leaf 4522419))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4473269) (leaf 106115288703145))) (.fork (leaf 136902151184565) (.fork (leaf 136901614280873) (leaf 136902151184553))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105015911276699) (leaf 105015911211163)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 106115557187757)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 106115691405487))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663)))) (.fork (.fork (leaf 4555199) (.fork (leaf 106115691421857) (leaf 106115691389089))) (.fork (leaf 106115557171361) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 1119166712108022117865006071876))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912724066501) (leaf 4473285)) (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076801860423673539772486))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 4506055) (.fork (leaf 4587975) (leaf 119310502125765)))) (.fork (.fork (leaf 110514274869385) (.fork (leaf 128107668906181) (leaf 119310502109321))) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 123709622460617) (leaf 136904835801289)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 120410416455883))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4440523)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4538827))) (.fork (leaf 4587979) (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4538829))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587981) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 131406606491851)))) (.fork (.fork (leaf 122609439694991) (.fork (leaf 122609439662223) (leaf 1143928535577249675704961974350))) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 4587983) (.fork (leaf 114912858317001) (leaf 123709085573325)))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 132506252353743))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 114912724066449) (.fork (leaf 132506252353741) (leaf 123709085556881)))) (.fork (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 120410953392339))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234)) (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 4522451) (leaf 121510330785989)))) (.fork (.fork (leaf 134705007206597) (leaf 121510330671253)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669)) (.fork (leaf 4424149) (.fork (leaf 4473301) (leaf 4522453)))) (.fork (.fork (leaf 122609976631495) (.fork (leaf 135804653068487) (leaf 1163737994057491022556762914902))) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 123710025179351)) (.fork (leaf 136905775325399) (.fork (leaf 4407767) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 122610245001371) (.fork (leaf 138003676356763) (leaf 120410684874907)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 123709890977997))) (.fork (leaf 139103053766861) (.fork (leaf 123709890928845) (leaf 139103322218709))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103053717709) (.fork (leaf 123710025195735) (leaf 123710025195727)))) (.fork (.fork (leaf 123710025162959) (leaf 123710025162911)) (.fork (leaf 123710025162847) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 47] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456927) (leaf 123710025212065)) (.fork (leaf 123710025179297) (.fork (leaf 141302345490593) (leaf 123709890961569)))) (.fork (.fork (leaf 141302345474209) (.fork (leaf 123709622460577) (leaf 141302345441441))) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 128, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 129208120270947) (leaf 127008828317795)) (.fork (leaf 127008828055651) (.fork (leaf 133606435217507) (leaf 129207851311203)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 134705544192197) (.fork (leaf 131407277777123) (leaf 128108608643271)))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127008828350631) (leaf 132506789404841)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904835670185) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 129207851638955)))) (.fork (.fork (leaf 132507057873069) (leaf 130307900154029)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058031) (leaf 131407411798191)))) (.fork (.fork (leaf 131407143362735) (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902751813742))) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 1228113899115946189564484649072))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 135805995344051) (.fork (leaf 138005018599603) (leaf 139104933028083))) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576213))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104664576181) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (leaf 136905640812661)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 90, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1238016210652010589123188785268) (leaf 1238015001726190974494014079092)) (.fork (leaf 141304224751861) (.fork (leaf 4424181) (leaf 4473333)))) (.fork (.fork (leaf 4522485) (.fork (leaf 4588021) (leaf 136905775538391))) (.fork (leaf 136905775440087) (.fork (leaf 1242968575345848894931856703606) (leaf 1242968575382764907675556167798))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407799) (leaf 4522487)) (.fork (leaf 4555255) (.fork (leaf 4588023) (leaf 136905641238745)))) (.fork (.fork (leaf 141303956185273) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955)))) (.fork (.fork (leaf 4588025) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163835))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 141304224768245) (leaf 139105067245789)))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4432411) (.fork (leaf 141304224751841) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224686305) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303419248833) (leaf 1267728283084220674327277207680)) (.fork (leaf 4424193) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1400875)))) (.fork (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735))) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1663051))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 33 (by decide)),⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1941613))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 50 (by decide)),⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))) (.fork (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 117107719839761))) (.fork (leaf 137998441078801) (.fork (leaf 98418035154991) (leaf 99517546799151))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 41 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 24 (by decide)),(uniqueC h sub rfl (by decide) 22 25 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138000454344751) (leaf 99517815234611)) (.fork (leaf 118209513185331) (.fork (leaf 117110135758901) (leaf 138003138699351)))) (.fork (.fork (leaf 1204235) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 1335435) (leaf 11677319179))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 24 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 24 42 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 41 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 11 0 (by decide))⟩,⟨(jointC h 4 1 11 0 (by decide)),⟨(jointC h 4 1 16 1 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))) :=
  ⟨⟨⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 1 32 1 (by decide))⟩⟩,⟨(jointC h 4 0 35 0 (by decide)),⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14228217940)))) (.fork (.fork (leaf 14362435670) (leaf 16107266160)) (.fork (leaf 16644137080) (.fork (leaf 16912572540) (leaf 10201751576))))) :=
  ⟨⟨⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩,⟨(jointC h 4 1 38 0 (by decide)),⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 42 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 4 1 59 0 (by decide)),⟨(jointC h 4 1 61 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422977096) (.fork (leaf 13691412556) (leaf 13825630286))))) :=
  ⟨⟨⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 16 1 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 32 1 (by decide))⟩⟩,⟨(jointC h 8 1 35 0 (by decide)),⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (.fork (leaf 16644202616) (leaf 16912638076)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) :=
  ⟨⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩,⟨(jointC h 11 0 22 0 (by decide)),⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (leaf 131951596797976) (.fork (leaf 136349643374616) (leaf 138548666662936))))) :=
  ⟨⟨⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩,⟨(jointC h 11 0 32 1 (by decide)),⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 38 0 (by decide)),⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩⟩,⟨(jointC h 11 0 55 0 (by decide)),⟨(jointC h 11 0 59 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 13422362659) (leaf 13423108168))))) :=
  ⟨⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩,⟨(jointC h 16 0 25 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 16644333688) (leaf 16912769148))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166))))) :=
  ⟨⟨⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩,⟨(jointC h 16 0 38 0 (by decide)),⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 55 0 (by decide)),⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966))))) :=
  ⟨⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 35 0 (by decide)),⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (leaf 131953475846196) (.fork (leaf 136351522422836) (leaf 138550545711156))))) :=
  ⟨⟨⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 32 0 (by decide)),⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩,⟨(jointC h 25 0 55 0 (by decide)),⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))) (.fork (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846))) (.fork (leaf 131953610063926) (.fork (leaf 136351656640566) (leaf 138550679928886))))) :=
  ⟨⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩,⟨(jointC h 26 0 55 0 (by decide)),⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 112163071557696) (leaf 113262583201856)))) (.fork (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 131954281152576))) (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 13422362691))))) :=
  ⟨⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩,⟨(jointC h 31 0 59 0 (by decide)),⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (leaf 16644595832)) (.fork (leaf 16913031292) (.fork (leaf 112163608428616) (leaf 113263120072776))))) :=
  ⟨⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩,⟨(jointC h 32 1 37 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 35 0 37 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 131954818023496) (.fork (leaf 136352864600136) (leaf 138551887888456)))) (.fork (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (leaf 131955086458956) (.fork (leaf 136353133035596) (leaf 138552156323916))))) :=
  ⟨⟨⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩,⟨(jointC h 35 0 55 0 (by decide)),⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 38 0 (by decide)),⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩⟩,⟨(jointC h 37 0 55 0 (by decide)),⟨(jointC h 37 0 59 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 138552290541646)))) (.fork (.fork (leaf 117661971955796) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 131955757547606))))) :=
  ⟨⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 41 0 59 0 (by decide)),⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 138555109113976)))) (.fork (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963))) (.fork (leaf 2302091) (.fork (leaf 2482187) (leaf 2531339))))) :=
  ⟨⟨⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 55 0 59 0 (by decide)),⟨(jointC h 55 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩⟩,⟨(endpointC h 4 1 11 0 (by decide)),⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3088395) (.fork (leaf 3088523) (leaf 3121291)))) (.fork (.fork (leaf 3137675) (leaf 3481739)) (.fork (leaf 3514507) (.fork (leaf 3530891) (leaf 3580043))))) :=
  ⟨⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 1 59 0 (by decide)),(endpointC h 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 62 0 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩,⟨(endpointC h 4 1 21 1 (by decide)),⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 3793035)))) (.fork (.fork (leaf 3940363) (.fork (leaf 3940491) (leaf 4071435))) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 2236563))))) :=
  ⟨⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 47 1 (by decide)),⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2302099) (leaf 2482323)) (.fork (leaf 2531475) (.fork (leaf 2547859) (leaf 2793619)))) (.fork (.fork (leaf 3022995) (leaf 3088531)) (.fork (leaf 3121299) (.fork (leaf 3137683) (leaf 3481747))))) :=
  ⟨⟨⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩,⟨(endpointC h 8 1 25 0 (by decide)),⟨(endpointC h 8 1 26 0 (by decide)),(endpointC h 8 1 41 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 1 61 0 (by decide)),⟨(endpointC h 8 1 62 0 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3580051) (leaf 3678355)) (.fork (leaf 3743891) (.fork (leaf 3776659) (leaf 3842195)))) (.fork (.fork (leaf 3858579) (.fork (leaf 3940499) (leaf 4071571))) (.fork (leaf 4137107) (.fork (leaf 4169875) (leaf 17516658712))))) :=
  ⟨⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩,⟨(endpointC h 8 1 35 1 (by decide)),⟨(endpointC h 8 1 37 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 42 1 (by decide)),⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩,⟨(endpointC h 8 1 59 1 (by decide)),⟨(endpointC h 8 1 61 1 (by decide)),(endpointC h 11 0 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18321965080) (leaf 20335231000)) (.fork (leaf 20737884184) (.fork (leaf 24764416024) (leaf 25301286936)))) (.fork (.fork (leaf 25569722392) (leaf 25703940120)) (.fork (leaf 28522512408) (.fork (leaf 28790947864) (leaf 28925165592))))) :=
  ⟨⟨⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩,⟨(endpointC h 11 0 25 0 (by decide)),⟨(endpointC h 11 0 55 0 (by decide)),(endpointC h 11 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 61 0 (by decide)),(endpointC h 11 0 62 0 (by decide))⟩,⟨(endpointC h 11 0 19 1 (by decide)),⟨(endpointC h 11 0 21 1 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133125144) (leaf 30669996056)) (.fork (leaf 30938431512) (.fork (leaf 31072649240) (leaf 32280608792)))) (.fork (.fork (leaf 33354350616) (.fork (leaf 33891221528) (leaf 34159656984))) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2301987))))) :=
  ⟨⟨⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 35 1 (by decide))⟩,⟨(endpointC h 11 0 37 1 (by decide)),⟨(endpointC h 11 0 38 1 (by decide)),(endpointC h 11 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 55 1 (by decide)),⟨(endpointC h 11 0 59 1 (by decide)),(endpointC h 11 0 61 1 (by decide))⟩⟩,⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2482211) (leaf 2531363)) (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3088419)))) (.fork (.fork (leaf 3088547) (leaf 3481635)) (.fork (leaf 3481763) (.fork (leaf 3530915) (leaf 3580067))))) :=
  ⟨⟨⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 59 0 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678371) (leaf 3743779)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3842211)))) (.fork (.fork (leaf 3940387) (.fork (leaf 3940515) (leaf 4071459))) (.fork (leaf 4071587) (.fork (leaf 4137123) (leaf 4169891))))) :=
  ⟨⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 35 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 1 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 47 1 (by decide)),⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322145326) (leaf 18859016238)) (.fork (leaf 20738064430) (.fork (leaf 22482894894) (leaf 24764596270)))) (.fork (.fork (leaf 25301467182) (leaf 25569902638)) (.fork (leaf 28522692654) (.fork (leaf 29327999022) (leaf 30133305390))))) :=
  ⟨⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩,⟨(endpointC h 22 0 25 0 (by decide)),⟨(endpointC h 22 0 38 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩,⟨(endpointC h 22 0 19 1 (by decide)),⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30670176302) (leaf 30938611758)) (.fork (leaf 32280789038) (.fork (leaf 33354530862) (leaf 33891401774)))) (.fork (.fork (leaf 18322194484) (.fork (leaf 18859065396) (leaf 24764645428))) (.fork (leaf 25301516340) (.fork (leaf 30133354548) (leaf 30670225460))))) :=
  ⟨⟨⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩,⟨(endpointC h 22 0 47 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 11 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩,⟨(endpointC h 25 0 59 0 (by decide)),⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938660916) (leaf 32280838196)) (.fork (leaf 33354580020) (.fork (leaf 34159886388) (leaf 18322210870)))) (.fork (.fork (leaf 18859081782) (.fork (leaf 20335476790) (leaf 20738129974))) (.fork (leaf 22885613622) (.fork (leaf 24764661814) (leaf 25301532726))))) :=
  ⟨⟨⟨(endpointC h 25 0 37 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 25 0 61 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 11 0 (by decide)),⟨(endpointC h 26 0 22 0 (by decide)),(endpointC h 26 0 25 0 (by decide))⟩⟩,⟨(endpointC h 26 0 41 0 (by decide)),⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25569968182) (leaf 28522758198)) (.fork (leaf 30133370934) (.fork (leaf 30670241846) (leaf 30938677302)))) (.fork (.fork (leaf 31072895030) (.fork (leaf 32280854582) (leaf 33354596406))) (.fork (leaf 33891467318) (.fork (leaf 34159902774) (leaf 18322292800))))) :=
  ⟨⟨⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 38 1 (by decide)),⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩,⟨(endpointC h 26 0 59 1 (by decide)),⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859163712) (leaf 20335558720)) (.fork (leaf 20738211904) (.fork (leaf 22483042368) (leaf 22885695552)))) (.fork (.fork (leaf 23019913280) (leaf 24764743744)) (.fork (leaf 25301614656) (.fork (leaf 25570050112) (leaf 26912227392))))) :=
  ⟨⟨⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩,⟨(endpointC h 31 0 25 0 (by decide)),⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28522840128) (leaf 28791275584)) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 30670323776)))) (.fork (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 31475630144))) (.fork (leaf 31609847872) (.fork (leaf 32280936512) (leaf 33354678336))))) :=
  ⟨⟨⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 21 1 (by decide))⟩,⟨(endpointC h 31 0 22 1 (by decide)),⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 37 1 (by decide)),⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩⟩,⟨(endpointC h 31 0 42 1 (by decide)),⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891549248) (leaf 34159984704)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2302019)))) (.fork (.fork (leaf 2482243) (leaf 2531395)) (.fork (leaf 3022915) (.fork (leaf 3088451) (leaf 3088579))))) :=
  ⟨⟨⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩,⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3580099) (.fork (leaf 3678403) (leaf 3743939)))) (.fork (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3940419))) (.fork (leaf 3940547) (.fork (leaf 4071491) (leaf 4071619))))) :=
  ⟨⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 37 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩,⟨(endpointC h 32 1 47 1 (by decide)),⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4137155) (leaf 4169923)) (.fork (leaf 17517051976) (.fork (leaf 18322358344) (leaf 18859229256)))) (.fork (.fork (leaf 20335624264) (leaf 20738277448)) (.fork (leaf 20872495176) (.fork (leaf 24764809288) (leaf 25301680200))))) :=
  ⟨⟨⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩,⟨(endpointC h 35 0 1 0 (by decide)),⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 25 0 (by decide))⟩,⟨(endpointC h 35 0 26 0 (by decide)),⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25570115656) (leaf 25704333384)) (.fork (leaf 28522905672) (.fork (leaf 28791341128) (leaf 29328212040)))) (.fork (.fork (leaf 30133518408) (.fork (leaf 30938824776) (leaf 31073042504))) (.fork (leaf 32281002056) (.fork (leaf 33354743880) (leaf 33891614792))))) :=
  ⟨⟨⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 62 0 (by decide))⟩,⟨(endpointC h 35 0 19 1 (by decide)),⟨(endpointC h 35 0 21 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 31 1 (by decide)),⟨(endpointC h 35 0 37 1 (by decide)),(endpointC h 35 0 38 1 (by decide))⟩⟩,⟨(endpointC h 35 0 47 1 (by decide)),⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34160050248) (leaf 18322391116)) (.fork (leaf 18859262028) (.fork (leaf 19127697484) (leaf 20738310220)))) (.fork (.fork (leaf 20872527948) (leaf 24764842060)) (.fork (leaf 25301712972) (.fork (leaf 25570148428) (leaf 25704366156))))) :=
  ⟨⟨⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩,⟨(endpointC h 37 0 11 0 (by decide)),⟨(endpointC h 37 0 13 0 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 26 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩,⟨(endpointC h 37 0 59 0 (by decide)),⟨(endpointC h 37 0 61 0 (by decide)),(endpointC h 37 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28522938444) (leaf 29328244812)) (.fork (leaf 30133551180) (.fork (leaf 30670422092) (leaf 31609946188)))) (.fork (.fork (leaf 32281034828) (.fork (leaf 33354776652) (leaf 33891647564))) (.fork (leaf 34160083020) (.fork (leaf 18859278414) (leaf 20335673422))))) :=
  ⟨⟨⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩,⟨(endpointC h 37 0 31 1 (by decide)),⟨(endpointC h 37 0 35 1 (by decide)),(endpointC h 37 0 42 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 47 1 (by decide)),⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩⟩,⟨(endpointC h 37 0 61 1 (by decide)),⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764858446) (leaf 25301729358)) (.fork (leaf 25570164814) (.fork (leaf 25704382542) (leaf 28522954830)))) (.fork (.fork (leaf 29328261198) (leaf 30133567566)) (.fork (leaf 30670438478) (.fork (leaf 30938873934) (leaf 32281051214))))) :=
  ⟨⟨⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩,⟨(endpointC h 38 0 61 0 (by decide)),⟨(endpointC h 38 0 62 0 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩,⟨(endpointC h 38 0 35 1 (by decide)),⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354793038) (leaf 33891663950)) (.fork (leaf 34160099406) (.fork (leaf 18322456660) (leaf 18859327572)))) (.fork (.fork (leaf 24764907604) (.fork (leaf 25301778516) (leaf 25570213972))) (.fork (leaf 25704431700) (.fork (leaf 28523003988) (leaf 30133616724))))) :=
  ⟨⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩,⟨(endpointC h 38 0 61 1 (by decide)),⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 55 0 (by decide)),⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 61 0 (by decide))⟩⟩,⟨(endpointC h 41 0 62 0 (by decide)),⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938923092) (leaf 32281100372)) (.fork (leaf 33354842196) (.fork (leaf 34160148564) (leaf 18859343958)))) (.fork (.fork (leaf 20738392150) (leaf 24764923990)) (.fork (leaf 25301794902) (.fork (leaf 25704448086) (leaf 28523020374))))) :=
  ⟨⟨⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),⟨(endpointC h 41 0 61 1 (by decide)),(endpointC h 42 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 25 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩,⟨(endpointC h 42 0 59 0 (by decide)),⟨(endpointC h 42 0 62 0 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30670504022) (leaf 30938939478)) (.fork (leaf 32281116758) (.fork (leaf 33354858582) (leaf 34160164950)))) (.fork (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 20335951984))) (.fork (leaf 20738605168) (.fork (leaf 22483435632) (leaf 25302007920))))) :=
  ⟨⟨⟨(endpointC h 42 0 35 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩,⟨(endpointC h 42 0 47 1 (by decide)),⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 42 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 7 0 (by decide)),⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩⟩,⟨(endpointC h 55 0 25 0 (by decide)),⟨(endpointC h 55 0 38 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26107314288) (leaf 26912620656)) (.fork (leaf 28523233392) (.fork (leaf 28791668848) (leaf 30133846128)))) (.fork (.fork (leaf 30670717040) (leaf 30939152496)) (.fork (leaf 31476023408) (.fork (leaf 32281329776) (leaf 33891942512))))) :=
  ⟨⟨⟨(endpointC h 55 0 1 1 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩,⟨(endpointC h 55 0 19 1 (by decide)),⟨(endpointC h 55 0 21 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩,⟨(endpointC h 55 0 41 1 (by decide)),⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34160377968) (leaf 18322751608)) (.fork (leaf 18859622520) (.fork (leaf 20738670712) (leaf 22483501176)))) (.fork (.fork (leaf 24765202552) (.fork (leaf 28523298936) (leaf 28791734392))) (.fork (leaf 30133911672) (.fork (leaf 30670782584) (leaf 30939218040))))) :=
  ⟨⟨⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩,⟨(endpointC h 59 0 11 0 (by decide)),⟨(endpointC h 59 0 25 0 (by decide)),(endpointC h 59 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 55 0 (by decide)),⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 21 1 (by decide))⟩⟩,⟨(endpointC h 59 0 31 1 (by decide)),⟨(endpointC h 59 0 35 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31073435768) (leaf 32281395320)) (.fork (leaf 33355137144) (.fork (leaf 34160443512) (leaf 18322784380)))) (.fork (.fork (leaf 18859655292) (.fork (leaf 20336050300) (leaf 20738703484))) (.fork (leaf 20872921212) (.fork (leaf 22483533948) (leaf 24765235324))))) :=
  ⟨⟨⟨(endpointC h 59 0 38 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩,⟨(endpointC h 59 0 55 1 (by decide)),⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 11 0 (by decide)),⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩⟩,⟨(endpointC h 61 0 26 0 (by decide)),⟨(endpointC h 61 0 38 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25302106236) (leaf 25704759420)) (.fork (leaf 28523331708) (.fork (leaf 29328638076) (leaf 30133944444)))) (.fork (.fork (leaf 30670815356) (.fork (leaf 30939250812) (leaf 31073468540))) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))) :=
  ⟨⟨⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩,⟨(endpointC h 61 0 19 1 (by decide)),⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 38 1 (by decide))⟩⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4276483) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 643768717489364360317315907589))))) (.fork (.fork (.fork (leaf 4276485) (leaf 4309253)) (.fork (leaf 4374789) (.fork (leaf 8246941245443) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 648721082183211673325238550535))) (.fork (leaf 4309255) (.fork (leaf 13745036271623) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 653673446877058986332691415044) (leaf 18143619719177)) (.fork (leaf 4227337) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43433863553039)) (.fork (leaf 44535522664463) (.fork (leaf 79715733987337) (leaf 44532435656719)))) (.fork (.fork (leaf 79720028971017) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128))))))) (.fork (.fork (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 4227345)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4374801) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 48934106112023)))))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 48930482233365)) (.fork (leaf 48929945329673) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 66526426636313))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4374809) (.fork (leaf 85214231765019) (leaf 698225385127853240133640929290))) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 51129505521691) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)))) (.fork (.fork (leaf 52229017165851) (leaf 18144022437905)) (.fork (leaf 18143888220177) (.fork (leaf 54428443107331) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 56628540203047) (.fork (leaf 727958917284696616160911966214) (leaf 727958917284660587363893002246)))) (.fork (.fork (leaf 34638307647527) (.fork (leaf 4210983) (leaf 32438747504683))) (.fork (leaf 58827026571307) (.fork (leaf 95111044505643) (leaf 95110776053797)))))) (.fork (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (.fork (leaf 95115071037477) (leaf 95111849811981))))) (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))) (.fork (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (leaf 747749031476021552104815771662) (.fork (leaf 69826437963823) (leaf 4210991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358447) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 62125695672337) (leaf 32439284441139)))) (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 757673105447744465411428859922) (.fork (leaf 31339772813363) (leaf 4210995))))) (.fork (.fork (.fork (leaf 64324987412501) (leaf 99513654485043)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)))) (.fork (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762606125262424593148619816980))) (.fork (leaf 66528305684533) (.fork (leaf 4227381) (leaf 4243765)))))) (.fork (.fork (.fork (.fork (leaf 4358453) (leaf 30239992635415)) (.fork (leaf 65424633258007) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (.fork (leaf 66528439902263) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4374839) (leaf 31339772813337)) (.fork (leaf 66524279136309) (.fork (leaf 66524279136281) (leaf 66524279119897)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 68723570860077) (leaf 33538661785629))) (.fork (leaf 68723570810925) (.fork (leaf 68723570745373) (leaf 69823216705591))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 802244386511778662864833232900) (.fork (leaf 802244386511814693861076803650) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4342085) (leaf 807196751205625974773244248070)) (.fork (leaf 52232641437767) (.fork (leaf 4391239) (leaf 817101480593356629586108497930)))) (.fork (.fork (leaf 4211019) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)))))) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849414) (leaf 62129856716879)) (.fork (leaf 69826438225999) (.fork (leaf 4211023) (leaf 62127843434513)))) (.fork (.fork (leaf 64327135158293) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062539150880236142612) (.fork (leaf 66528305946709) (leaf 65426781003799))))) (.fork (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865689) (.fork (leaf 51133398278171) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 68725718605909) (leaf 68725987057749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 861672762837928402911926779932)) (.fork (leaf 861672761804897222335639683100) (.fork (leaf 861672762837928402911926845516) (leaf 4227421)))) (.fork (.fork (leaf 4342109) (leaf 69825364418639)) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 866625126424957557949212508190))))) (.fork (.fork (.fork (leaf 4211039) (leaf 4366867)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 57731273482311))) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4276583) (leaf 66528037642343)))))) (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 891386950115555052973120356392)) (.fork (leaf 70926621089897) (.fork (leaf 4309353) (leaf 62129722712109)))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929871) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 69826438324271) (leaf 69826438094895)))) (.fork (.fork (leaf 70927023743087) (.fork (leaf 70926084202601) (leaf 70926084153425))) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 68727597867123)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528305913909))) (.fork (leaf 68727329169461) (.fork (leaf 69827109511283) (leaf 66528440377399)))))) (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975260727) (leaf 70927023808631)) (.fork (leaf 66528440393833) (.fork (leaf 66528306077785) (leaf 66528306077753))))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))) (.fork (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483)))) (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 137997233119347) (.fork (leaf 137997233119339) (leaf 137997233119323))))) (.fork (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551)))) (.fork (.fork (leaf 4292989) (.fork (leaf 69827243728959) (leaf 945862961526514563876414799934))) (.fork (leaf 4211071) (.fork (leaf 4235779) (leaf 4260223)))))) (.fork (.fork (.fork (.fork (leaf 4292991) (leaf 4325759)) (.fork (leaf 4358527) (.fork (leaf 70927023841401) (leaf 70927023841393)))) (.fork (.fork (leaf 70927023841377) (.fork (leaf 70927023808625) (leaf 70926889590897))) (.fork (leaf 80823165411331) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 108311090339971)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 4571525) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4571527))))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888))) (.fork (leaf 128106594902153) (.fork (leaf 4456841) (leaf 85221614641283)))))) (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 113811198713999) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823)) (.fork (leaf 4456847) (.fork (leaf 79724190703633) (leaf 114909770817673)))) (.fork (.fork (leaf 88520417943569) (.fork (leaf 97317584773137) (leaf 990414902064898750246649168008))) (.fork (leaf 123709085196433) (.fork (leaf 4424081) (leaf 4506001))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (leaf 117110136283269)) (.fork (leaf 1000319631452539333066965942292) (.fork (leaf 1000319631452557349114944307220) (leaf 1000319630567095617528907464724))))) (.fork (.fork (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4522389)))) (.fork (.fork (leaf 4571541) (.fork (leaf 1005271996146404661023355322390) (leaf 1005262323854377006304043515926))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4522391)))))) (.fork (.fork (.fork (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (.fork (leaf 88521223397525) (leaf 88521223397517))))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4440477)) (.fork (leaf 88521357615255) (.fork (leaf 105014166282395) (leaf 122606352326811)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 123705863938193)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 123708011454497) (.fork (leaf 1030024147065341137164166103072) (leaf 141302345244833)))) (.fork (.fork (leaf 4424097) (leaf 4571553)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 4456871))) (.fork (leaf 4555175) (.fork (leaf 128104447402149) (leaf 128105521160359)))))) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 129204361732267) (.fork (leaf 95119232770093) (leaf 95119232573485)))) (.fork (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4489645)) (.fork (leaf 4571565) (.fork (leaf 105015105904807) (leaf 105015105872015))))) (.fork (.fork (.fork (leaf 131404458746023) (leaf 105015105871919)) (.fork (leaf 105015105675311) (.fork (leaf 131404458745903) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4489647))) (.fork (leaf 4571567) (.fork (leaf 97318524526761) (leaf 106114751783085)))))) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (.fork (leaf 1074605100974805312646807699506) (leaf 4522419))))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4473269) (leaf 106115288703145))) (.fork (leaf 136902151184565) (.fork (leaf 136901614280873) (leaf 136902151184553))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105015911276699) (leaf 105015911211163)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 106115557187757)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139100905971885) (leaf 106115691405487))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663)))) (.fork (.fork (leaf 4555199) (.fork (leaf 106115691421857) (leaf 106115691389089))) (.fork (leaf 106115557171361) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585))))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 1119166712108022117865006071876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912724066501) (leaf 4473285)) (.fork (leaf 4587973) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076801860423673539772486))))) (.fork (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 4506055) (.fork (leaf 4587975) (leaf 119310502125765)))) (.fork (.fork (leaf 110514274869385) (.fork (leaf 128107668906181) (leaf 119310502109321))) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))))) (.fork (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 123709622460617) (leaf 136904835801289)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 120410416455883))))) (.fork (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4440523)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4538827))) (.fork (leaf 4587979) (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4538829))))) (.fork (.fork (.fork (leaf 4587981) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 131406606491851)))) (.fork (.fork (leaf 122609439694991) (.fork (leaf 122609439662223) (leaf 1143928535577249675704961974350))) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)))))) (.fork (.fork (.fork (.fork (leaf 132507191877839) (leaf 4407759)) (.fork (leaf 4587983) (.fork (leaf 114912858317001) (leaf 123709085573325)))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 132506252353743))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 114912724066449) (.fork (leaf 132506252353741) (leaf 123709085556881)))) (.fork (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 120410953392339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 1153833264669805403740172337234)) (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 4522451) (leaf 121510330785989)))) (.fork (.fork (leaf 134705007206597) (leaf 121510330671253)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669)) (.fork (leaf 4424149) (.fork (leaf 4473301) (leaf 4522453)))) (.fork (.fork (leaf 122609976631495) (.fork (leaf 135804653068487) (leaf 1163737994057491022556762914902))) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)))))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 123710025179351)) (.fork (leaf 136905775325399) (.fork (leaf 4407767) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 122610245001371) (.fork (leaf 138003676356763) (leaf 120410684874907)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 123709890977997))) (.fork (leaf 139103053766861) (.fork (leaf 123709890928845) (leaf 139103322218709))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103053717709) (.fork (leaf 123710025195735) (leaf 123710025195727)))) (.fork (.fork (leaf 123710025162959) (leaf 123710025162911)) (.fork (leaf 123710025162847) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (leaf 123710025212065)) (.fork (leaf 123710025179297) (.fork (leaf 141302345490593) (leaf 123709890961569)))) (.fork (.fork (leaf 141302345474209) (.fork (leaf 123709622460577) (leaf 141302345441441))) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001))))) (.fork (.fork (.fork (leaf 129208120270947) (leaf 127008828317795)) (.fork (leaf 127008828055651) (.fork (leaf 133606435217507) (leaf 129207851311203)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 134705544192197) (.fork (leaf 131407277777123) (leaf 128108608643271)))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 132506789404841)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))))) (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 129207851638955)))) (.fork (.fork (leaf 132507057873069) (leaf 130307900154029)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058031) (leaf 131407411798191)))) (.fork (.fork (leaf 131407143362735) (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902751813742))) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 1228113899115946189564484649072)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 135805995344051) (.fork (leaf 138005018599603) (leaf 139104933028083))) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576213)))))) (.fork (.fork (.fork (.fork (leaf 139104664576181) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (leaf 136905640812661)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421))))) (.fork (.fork (.fork (leaf 1238016210652010589123188785268) (leaf 1238015001726190974494014079092)) (.fork (leaf 141304224751861) (.fork (leaf 4424181) (leaf 4473333)))) (.fork (.fork (leaf 4522485) (.fork (leaf 4588021) (leaf 136905775538391))) (.fork (leaf 136905775440087) (.fork (leaf 1242968575345848894931856703606) (leaf 1242968575382764907675556167798))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4522487)) (.fork (leaf 4555255) (.fork (leaf 4588023) (leaf 136905641238745)))) (.fork (.fork (leaf 141303956185273) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955)))) (.fork (.fork (leaf 4588025) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163835)))))) (.fork (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 141304224768245) (leaf 139105067245789)))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725))))) (.fork (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4432411) (.fork (leaf 141304224751841) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224686305) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 1267728283084220674327277207680)) (.fork (leaf 4424193) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))))) (.fork (.fork (.fork (leaf 1286173) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1400875)))) (.fork (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735))) (.fork (leaf 1613893) (.fork (leaf 1630279) (leaf 1663051)))))) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1892455) (.fork (leaf 1908841) (leaf 1941613))))) (.fork (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))) (.fork (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 117107719839761))) (.fork (leaf 137998441078801) (.fork (leaf 98418035154991) (leaf 99517546799151))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138000454344751) (leaf 99517815234611)) (.fork (leaf 118209513185331) (.fork (leaf 117110135758901) (leaf 138003138699351)))) (.fork (.fork (leaf 1204235) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 1335435) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))))) (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 14227767307) (leaf 14228217940)))) (.fork (.fork (leaf 14362435670) (leaf 16107266160)) (.fork (leaf 16644137080) (.fork (leaf 16912572540) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422977096) (.fork (leaf 13691412556) (leaf 13825630286)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (.fork (leaf 16644202616) (leaf 16912638076)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (leaf 131951596797976) (.fork (leaf 136349643374616) (leaf 138548666662936)))))) (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 16644333688) (leaf 16912769148))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (leaf 131953475846196) (.fork (leaf 136351522422836) (leaf 138550545711156)))))) (.fork (.fork (.fork (.fork (leaf 105565330604086) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))) (.fork (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846))) (.fork (leaf 131953610063926) (.fork (leaf 136351656640566) (leaf 138550679928886))))) (.fork (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 112163071557696) (leaf 113262583201856)))) (.fork (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 131954281152576))) (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 13422362691)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (leaf 16644595832)) (.fork (leaf 16913031292) (.fork (leaf 112163608428616) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 131954818023496) (.fork (leaf 136352864600136) (leaf 138551887888456)))) (.fork (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (leaf 131955086458956) (.fork (leaf 136353133035596) (leaf 138552156323916)))))) (.fork (.fork (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 138552290541646)))) (.fork (.fork (leaf 117661971955796) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 131955757547606))))) (.fork (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 138555109113976)))) (.fork (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2301963))) (.fork (leaf 2302091) (.fork (leaf 2482187) (leaf 2531339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3088395) (.fork (leaf 3088523) (leaf 3121291)))) (.fork (.fork (leaf 3137675) (leaf 3481739)) (.fork (leaf 3514507) (.fork (leaf 3530891) (leaf 3580043))))) (.fork (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 3793035)))) (.fork (.fork (leaf 3940363) (.fork (leaf 3940491) (leaf 4071435))) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 2236563)))))) (.fork (.fork (.fork (.fork (leaf 2302099) (leaf 2482323)) (.fork (leaf 2531475) (.fork (leaf 2547859) (leaf 2793619)))) (.fork (.fork (leaf 3022995) (leaf 3088531)) (.fork (leaf 3121299) (.fork (leaf 3137683) (leaf 3481747))))) (.fork (.fork (.fork (leaf 3580051) (leaf 3678355)) (.fork (leaf 3743891) (.fork (leaf 3776659) (leaf 3842195)))) (.fork (.fork (leaf 3858579) (.fork (leaf 3940499) (leaf 4071571))) (.fork (leaf 4137107) (.fork (leaf 4169875) (leaf 17516658712)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18321965080) (leaf 20335231000)) (.fork (leaf 20737884184) (.fork (leaf 24764416024) (leaf 25301286936)))) (.fork (.fork (leaf 25569722392) (leaf 25703940120)) (.fork (leaf 28522512408) (.fork (leaf 28790947864) (leaf 28925165592))))) (.fork (.fork (.fork (leaf 30133125144) (leaf 30669996056)) (.fork (leaf 30938431512) (.fork (leaf 31072649240) (leaf 32280608792)))) (.fork (.fork (leaf 33354350616) (.fork (leaf 33891221528) (leaf 34159656984))) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2301987)))))) (.fork (.fork (.fork (.fork (leaf 2482211) (leaf 2531363)) (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3088419)))) (.fork (.fork (leaf 3088547) (leaf 3481635)) (.fork (leaf 3481763) (.fork (leaf 3530915) (leaf 3580067))))) (.fork (.fork (.fork (leaf 3678371) (leaf 3743779)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3842211)))) (.fork (.fork (leaf 3940387) (.fork (leaf 3940515) (leaf 4071459))) (.fork (leaf 4071587) (.fork (leaf 4137123) (leaf 4169891))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322145326) (leaf 18859016238)) (.fork (leaf 20738064430) (.fork (leaf 22482894894) (leaf 24764596270)))) (.fork (.fork (leaf 25301467182) (leaf 25569902638)) (.fork (leaf 28522692654) (.fork (leaf 29327999022) (leaf 30133305390))))) (.fork (.fork (.fork (leaf 30670176302) (leaf 30938611758)) (.fork (leaf 32280789038) (.fork (leaf 33354530862) (leaf 33891401774)))) (.fork (.fork (leaf 18322194484) (.fork (leaf 18859065396) (leaf 24764645428))) (.fork (leaf 25301516340) (.fork (leaf 30133354548) (leaf 30670225460)))))) (.fork (.fork (.fork (.fork (leaf 30938660916) (leaf 32280838196)) (.fork (leaf 33354580020) (.fork (leaf 34159886388) (leaf 18322210870)))) (.fork (.fork (leaf 18859081782) (.fork (leaf 20335476790) (leaf 20738129974))) (.fork (leaf 22885613622) (.fork (leaf 24764661814) (leaf 25301532726))))) (.fork (.fork (.fork (leaf 25569968182) (leaf 28522758198)) (.fork (leaf 30133370934) (.fork (leaf 30670241846) (leaf 30938677302)))) (.fork (.fork (leaf 31072895030) (.fork (leaf 32280854582) (leaf 33354596406))) (.fork (leaf 33891467318) (.fork (leaf 34159902774) (leaf 18322292800))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18859163712) (leaf 20335558720)) (.fork (leaf 20738211904) (.fork (leaf 22483042368) (leaf 22885695552)))) (.fork (.fork (leaf 23019913280) (leaf 24764743744)) (.fork (leaf 25301614656) (.fork (leaf 25570050112) (leaf 26912227392))))) (.fork (.fork (.fork (leaf 28522840128) (leaf 28791275584)) (.fork (leaf 28925493312) (.fork (leaf 29328146496) (leaf 30670323776)))) (.fork (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 31475630144))) (.fork (leaf 31609847872) (.fork (leaf 32280936512) (leaf 33354678336)))))) (.fork (.fork (.fork (.fork (leaf 33891549248) (leaf 34159984704)) (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2302019)))) (.fork (.fork (leaf 2482243) (leaf 2531395)) (.fork (leaf 3022915) (.fork (leaf 3088451) (leaf 3088579))))) (.fork (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3580099) (.fork (leaf 3678403) (leaf 3743939)))) (.fork (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3940419))) (.fork (leaf 3940547) (.fork (leaf 4071491) (leaf 4071619))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4137155) (leaf 4169923)) (.fork (leaf 17517051976) (.fork (leaf 18322358344) (leaf 18859229256)))) (.fork (.fork (leaf 20335624264) (leaf 20738277448)) (.fork (leaf 20872495176) (.fork (leaf 24764809288) (leaf 25301680200))))) (.fork (.fork (.fork (leaf 25570115656) (leaf 25704333384)) (.fork (leaf 28522905672) (.fork (leaf 28791341128) (leaf 29328212040)))) (.fork (.fork (leaf 30133518408) (.fork (leaf 30938824776) (leaf 31073042504))) (.fork (leaf 32281002056) (.fork (leaf 33354743880) (leaf 33891614792)))))) (.fork (.fork (.fork (.fork (leaf 34160050248) (leaf 18322391116)) (.fork (leaf 18859262028) (.fork (leaf 19127697484) (leaf 20738310220)))) (.fork (.fork (leaf 20872527948) (leaf 24764842060)) (.fork (leaf 25301712972) (.fork (leaf 25570148428) (leaf 25704366156))))) (.fork (.fork (.fork (leaf 28522938444) (leaf 29328244812)) (.fork (leaf 30133551180) (.fork (leaf 30670422092) (leaf 31609946188)))) (.fork (.fork (leaf 32281034828) (.fork (leaf 33354776652) (leaf 33891647564))) (.fork (leaf 34160083020) (.fork (leaf 18859278414) (leaf 20335673422)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24764858446) (leaf 25301729358)) (.fork (leaf 25570164814) (.fork (leaf 25704382542) (leaf 28522954830)))) (.fork (.fork (leaf 29328261198) (leaf 30133567566)) (.fork (leaf 30670438478) (.fork (leaf 30938873934) (leaf 32281051214))))) (.fork (.fork (.fork (leaf 33354793038) (leaf 33891663950)) (.fork (leaf 34160099406) (.fork (leaf 18322456660) (leaf 18859327572)))) (.fork (.fork (leaf 24764907604) (.fork (leaf 25301778516) (leaf 25570213972))) (.fork (leaf 25704431700) (.fork (leaf 28523003988) (leaf 30133616724)))))) (.fork (.fork (.fork (.fork (leaf 30938923092) (leaf 32281100372)) (.fork (leaf 33354842196) (.fork (leaf 34160148564) (leaf 18859343958)))) (.fork (.fork (leaf 20738392150) (leaf 24764923990)) (.fork (leaf 25301794902) (.fork (leaf 25704448086) (leaf 28523020374))))) (.fork (.fork (.fork (leaf 30670504022) (leaf 30938939478)) (.fork (leaf 32281116758) (.fork (leaf 33354858582) (leaf 34160164950)))) (.fork (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 20335951984))) (.fork (leaf 20738605168) (.fork (leaf 22483435632) (leaf 25302007920))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26107314288) (leaf 26912620656)) (.fork (leaf 28523233392) (.fork (leaf 28791668848) (leaf 30133846128)))) (.fork (.fork (leaf 30670717040) (leaf 30939152496)) (.fork (leaf 31476023408) (.fork (leaf 32281329776) (leaf 33891942512))))) (.fork (.fork (.fork (leaf 34160377968) (leaf 18322751608)) (.fork (leaf 18859622520) (.fork (leaf 20738670712) (leaf 22483501176)))) (.fork (.fork (leaf 24765202552) (.fork (leaf 28523298936) (leaf 28791734392))) (.fork (leaf 30133911672) (.fork (leaf 30670782584) (leaf 30939218040)))))) (.fork (.fork (.fork (.fork (leaf 31073435768) (leaf 32281395320)) (.fork (leaf 33355137144) (.fork (leaf 34160443512) (leaf 18322784380)))) (.fork (.fork (leaf 18859655292) (.fork (leaf 20336050300) (leaf 20738703484))) (.fork (leaf 20872921212) (.fork (leaf 22483533948) (leaf 24765235324))))) (.fork (.fork (.fork (leaf 25302106236) (leaf 25704759420)) (.fork (leaf 28523331708) (.fork (leaf 29328638076) (leaf 30133944444)))) (.fork (.fork (leaf 30670815356) (.fork (leaf 30939250812) (leaf 31073468540))) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [281815159004980933183323050757386932224,281815159094112616011870430550123876353,43893531317140859200334999466348547,304684727966685084236812293,29856974738307892275596510602104839,244597423605448176702958263867608043535,186104251986542214742887145169368649745,244597423605448176703030374238472605736,297767599082865471574570125482344321069,249914984625695158228834904699001540655,337644682622688423273183280481670402096,34387775710035903254577,337644439144631823594504201035474407475,20771693305280312827445610525757504,297767842154853557047076814216054706274,200727545010089187232405967261389066340,200727545178449032575217684647669960805,1911588589766211018007340781683,2535586541190792238241093783668,3644649027684030516660369002613,128285268900949185862468350971773489272,186104251986542214890497141950568993035,305741587804228498985678562294759821584,186104251986539797038821883895200616780,43974660955555465882030788471492967,204715715923834479875035254791665914259,1034939117892732823195694131521469432280312127869621115794916069333778109663878561512466518425,15543018729360432993925645950751623419447332046790790613828920725860170933362380804551,22717804197570936019325552790082027,2228539930171862519384753443320,15543233681999772381165413996310629538681640554351420275747998489565625480783908311551]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 7273543700126395473625199790277037733632118692931204567253381044540400955621501123469858381302029018618865844174209621488592174821971362039207461429744877510317554274016104822292749998487490224672136114080460596123775206215697441746330685536615339994436668285732922063471761418550976291670794333213994441063239176987341363474354386194289367047777188848199722880856733215491685488620650375648389689287565233883450113654928845823382506095260703487586652299784293717709049411505684307768471327544483053334135234334065607157817276513759506465929734201694169890476404948993768888479096790138785082694537778874734258163162953663165032798690648973780745782094918572673703270213573849665057950248607435080410193654678408806075254184982910741157114747370491434724428537382793795454234768566509130670599070437580465635263593882348626248995610308648112383136870917444055567695338621114198410580722063771883279118678491363499091649580522436967166575489182309969447976489380036566483928584966884650679085788303030351560404915072020083946044933918935343794064494004268065397435667831955982331825848053175090344374779567693773672382076698565601165415861103567652229624139631120335440988084776481472112282484952272955588895245547934469339685988131575895765169985577161339491815898911196190789840060111654137183075565443091740534112067976305236737354357535141526407253507069309457323225120535506545227356979829287561608236667190594127487335048801916263551664132574493054466618160413249845741846524603234133455851976236125481390032653744307153481001626244849112490023302510202269744163242625391517433045541803551464566163666384082526467862222832071523317676373057865662084610887442486028870171912881219053446711550418009874845059859978240543796478632863525637695713568708106366684848606239486274263026004143188474756100250593103717184793144516773836767799267050325911072001156910194644848919604880534430672779773470935906403293003815710506855569009835522466263313376393261289820343391498997060864885342397613723563461357713969395485463066065850029304572962646101999710767928388102715553160228210090183785030771129589486883500947189638134549696923377630793052677940661725539787295150936212287389655465786483116629714630119975396004623898463984098848367507307244897333681838792491319527856078263384636875023682772687311538023213500385778059387303888909068900051007412206385942073594153496021885847061344670876408053144746378568360250509397465339140648843031942161873363077672370568489536935029143070844282231207052953611910449578214305643413435691677262055064832045166041489212450547860726977544128369677704609897905844978407597109814452566844547352935267049492835164998243175214796436245300585202325631499670851929048540288849065155087583302232921018656400667181334130636491610800742140923058599835338504626793144760542679003270011808838895351173081569689377509290772634238392383614692582478550933927294450503694784887889885135018)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2795589178279578608743152335584827031729545696354209436214,38944762041267400733681391961641601,252573765135816230549585931142220649093,180786690887057399296261342489443832477,2341300876828104719811335405163223560131238,180786690887057399296261375476134843048,4536095224758256227553485591209,32886730854116157514563312765433374896712696566445,297767599241321796603098800669432222383,29856974738307891843248747082846899,249914984625687904231195323970551976628,25151990491887668129870123727786678,329669314529127012267222960764056244919,40161567950068951842328705229722298,334986226631124635566015799560618382011,38944762046103104174287087970194285,22717804196366732980586534314742654,8478221253777267287619126325423877589240316933547542380895837851518063069246918795872205587715021,2308629783299049774904388932634775343338448,40891873363221060489675871935042514,204715716399240931661029344854877541332,13738239170499473369203402596375472641592136661,43567269502090665129625028923593687,4753999269073820604872522732504,22717804196366732980586532435137498,281811994949073091083036218040371123163,34400878286054996355003299541554142,334986226631124635566015735788138664927,140940973024,3644650234838908657026756776929,19982861662626053416401790695795479808386798563,297766625527204496884829708158133867492,281815159004971260743622292214492959718,337644439194149424428049649083057312745,3644650234838908665822849799146,337644682622678749505226878858565653484,24989711405599679413259709092336622,147387618287,200728924778480370160554273330523476976,111951057906,310727143257405572244050931,29856974738307892383682901658997748,149531235317,129667011574,1393942805241865055381543468358171901039612,146314007549,139865003006,149533529087]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 206575061963821247004335339547778531355357189443254405808935920363530825832067823298161836532111331829966564504855913463809165888621298505919818488336272668167378680924408797135776155638274671761729469943384082305829574238971234834516298210370192983898632166942684536932035916406559802002156043697834790406938423009475963162546670681395545929022186135224976295748950215955200190281886341126556532091631915673709035878251570326500180199485555134827611634308618708079274390390857112060866585103802157280655995775514463793238903022507265773048465144628011342819705843632323084460769937567449991236911647356294812980533545548149572165704767359824915761539926161995658753978603057286105200753829268633716207755531475324686180532473345144654611923219093784486288059658109130767068067507207513635853812368873473075526960223163547161793293387937220632033516612260692014501437730464942114943599246046749139831559561368628924136174090825287272351242831351761112345161248612066816125161832996512927493473872328037007271434054653351399007114564459960407116033720402003846503926813639215536537811921125189059281830984015611068139108409141811303089605411527696335152078234130681050852023667328887608591620346425831779779542143332460336679551546900653789988441468699623973540960935612351500743602629826063333732659136522497123262570873730565801230021745776136457920594447485375346366934701003075908214896789055050259638704299066116640942816011531747378313463247206936411443832148043574271322492472659067131032050252044693813966351847555368632214168488407516438466905742502103824824240087301262439607659451606660957499495450472183608649366979897152375519903883583189272466788174108157142862116301599046192270463528360876409373500013339905487914850255248077356813428926268566825513140507155291400323809208788299608888091073456016645534036874350939334055107827816708882615719172446427020957321599725645038882891963960121762528316795996751400555736392150222634032150635145457455309771756503412535616310630565725487768496578742303686933677377610493255034801772696231337353551753394766679338100068163052260864089355500752936178118907026105530510711568806416055381356194224694621851436105175641021298177162034755710271097193210968389253564259944532840363354817595612000890485741725468933301684051138132308570489955822247913323361333712532122065192819942129960304734943331599896571411411678090182319894550429162983089047765464535814581403221367572925132479434752204029803438745467869298205492547148108814764209297046918338275273849575056088221434324126943440747865853652355174597041387725102861918181780721536027561195254039345043657936230671121300722826080398017078201713805196125903612113520394442965666434104552755487841929844032270200831478466699472353992350791272481858597263878336202394589140183988289205772884987355540667242110422246032099671346332029164772678438510906522736410107131034439051137903441060290717117073421416963825599949157290171240579306074103536540874426958042984408502839804787889538813526548)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [136650200065,170159033773666788687159109982517728259,310727143239329597863498757,272040336582231908244263942,223676219365146526047015947,3644632100508856551023087981580,281709381577642519368963086,3723878398533872701730916635665,310722420152270789985178643,30506011848043778176203174583112725,2991094064391856910206391096343,34388352219162156209178,2206991148294064896001969964121238533673771585601999574047,43162096766047774152942870219265058,186104251986539797038821883895201076259,751328401830199965595201289394025873053751355124290596,43242750948432238402841872903017510,40242836255903469238386607994999849,289791500574969112473387018223030506540,41216362200273177273388948142855216,3723878398533908730527130326078,4575694797429831507103958144073,20991059122413396394880622495019825286876602787495307253255376599743928248554658382988983380514162063876932640883594984789069,4912455596463784758257670165583,2911758289621937579575088452688,148459852881,36348583891762914624395108503524434,297766625527204496884829701561064100947,38944762046103104066176506045404246,337644439194159096572332202881644893272,311059879228909325849004238567654429785,34887794776707811614253449079100509,7405832655303098032860190200639126858159774909499028280418,4952060006904763897976056321123,42594189297145527381072347183256677,7413156490676992773652318755992381105626077235512176848992432272232129403166201912999921192620918420768134246,7413156490676992773652318755940502629709407673698872793328829348663122741239143472831177558462068052853888103,1377612573726014577452667119676556716020850,83725506942147299769180255957277744220964241320049792995226109978623667905052272909847769141253772919288969139315,6147417493274073930853086101038109841959578961566107299030551958688890,44542568424457712653901311507502204,200727545010123037155373195676716569725,206045106198739534249954757431967028351,40242836246231324181125711494943876,41945152189828673927506035142104199,909405818912699452859273882662080536764318834103558795099174050632915432159140396622268432003312218379402,1408687486448392713068984534490515014759569891421060681697388272601024470626738814963516555117321175869863060834741347967707021153419,2693952182760441666778899551374,3268289863133308068728265839759,30506011848044368562085525836174480,200727545010068633427437175704557556883,82523053139767097156500841891721603662947891855008733221423977001199176884193593386794355254080771343336618431637,170155869668251019964563625116552664215,30830530399284353119650679734310041,305741587804222453912633502745214981275,2562385144524212973544580221246659489316452256002836186443013230036712287992417366779618830736225417499571376873141277854,2911758290802529200292499756192,30506011848043777671793419247850657,4476666848432088471460024292514,24502874146735860711267074377716899,20991059107636591832339501847304657818755474896704444888396093752288842463213291270813938772140898144803419386018300656981160,5031294213457524220588436395177,1481023850745307100354381416260042962179243,1101580559825538042718301262144090851154053824177018030,62682565400493754047388289526748690702011621968484262699990685032659149737953539731888573567976981621621433406641,2351395859370680933709958417440638025932855043324723299176850608440637018291667941180607981434276128530849254351651702384376638706868,38944454997077333451023074685097143,380176407275923842260080016913644009504578146004178104,81921826238576995850258914575646939630273213409141219080824812671451006071692412100743195762745006836859044730042,34401264537855543892709526683784383,42837340469862738669863241236419779,43486615319706200879726026239841477,82372746414469571830013694850230492339529344458531616496000612537985190204514416921888225970434882427841176245450,82973973315659673136353401883008562618537519191052146382901679026697435714943756683414932914021383215817351599307,45110475893359959425771834543510735,45434994447018386152554990564086992,138791064785,138791326930,138791195859,138790802644,138791982293,138792113366,138792637655,138793686232,41944676733798531495709248820712665,41944914447302065171209562179835098,139867362523,42269195287456958222492404841288924,145239020765,145236923614,145238234335,145238627552,145238758625,145239282914,145240069347,81320599337386894543821427826165463104931542389967673447621844023774685863334913863740941366907769767384267724004,81320599337386894543919207542868869351265038676620689193923746182738760561263072339216488819158506048882869376229,146312369383,146312434920,81921826238576995850161134858943533383939717122488203334522910512486931373764253625267648310494270555360443077865,44218049870799285927118155486926058,140937827564,142011307248,142014190833,142014452978,143085311219,143085049076,143086753013,143087539446,43242988661935772078342186262140151,144159053048,144160036089,144158790906,147385390332,147386438909,147384997118,147386045695,147385914624,147387487489,147384341763,148459721988,148457952517,148461098246,148459787527,148459918600,83124280040957198462840548924499673941956066587529263108325043489911422394622933148321062197667272131312793785609,44867086978116139380684467528078602,149531694347,149534315788,149533660429,83725506942147299769278035673981150467297737606702808741528012137587742602980431385323316593504509200787570791694,150607009039,150605436176,150606222609,150606419218,150605960467,150605567254,84326733843337401075519962990055814499972416052570322882127176467335913415481612671374476084840273707265144493336,84326733843337401075617742706759220746305912339223338628429078626299988113409771146850023537091009988763746145561,42594367514562262008261894023058714,42918886068220688735045050043634971,43567923175537542188611362084787484,132933509403897990269499990891456271645,101032037465407240665561353438248473886,42918905877679464124297081197401375,135593912704869853809877137286362436896,42595338120010274713030112283137313,44542112777886345611356556604085538,45515668438861625791706024665814307,159523262527675440884594720916302337316,45515688248320401180953658309940517,44217831937731452542039522345358630,44461379309302662587322272380753191,19148456740462739700920826275927336,45516064608692549449367529447626025,156865131292377609901809105535169205546,164843419934070030979772996301038032171,159526507950930367488157768059916391724,156864482255270293048355539223127790893,156864157617870763629943435240900662574,304677643984516255468393775,40242836246231619887554211526120752,7413156490676992773652318755992381105626090720422627114881331969079678169908609567380383830227608343872116017,909405818912699452861216618254169384065834882949164878438220932582668907501338339628469913676319278863666,7963596158515110566555069084425153219886032872454843947672657657823951548147001456817055396915951816467911987,26286993318058866233089087030531380,7413156490676992773637398937431403266336679273788098991655883998988774868957209475286107164870174226262365493,37159692081219635016118158491751734,70047594940076596211936798118121888565110888393023507781849774121116754696269574617312531752253792037902869435703,70047594940076596211936798118000471759346780326091041412673304189451604268828815897234293476645110520077543904568,29857420399139886651724736125900089,2614616411533125862831633339706,3723878398533908730527935632699,3723878398533872701730916668732,3723878398533908756916214699325,5070913132336882697309108835646,3723869935610413541557664486719,3763492480381300689683561190720,3723878398533908756920510715201,3466348180898894755140371158338,3644650234838872628229737813315,4417277155518394959670354580804,4753961791930654664802058638661,4753999269073784576075503768902,4912455596463784758257938601287,29856974740725743914825768683083080,3941811461496542637806823085385,3307908780684068547398021354826,3307889435804919377075756275019,3307908778618033211142551573836,3307908780684086572792720856397,2753282622960706511864854680910,4991683760158784831759117456719,4991683760158820860556136420688,4952064842608042356492755146065,3723878398533908756920509666642,216680227991626146631373964474400740691,3446574990340905884939637888340,41216362200272439403626001102968149,5031297842006212819711761978710,3446541139975180761164048897367,4991675297235325671585865274712,4991683760158820886948710454617,4991683760158820886944415487322,4575694797429831507103957063003,4575714142308998702820923479388,215350837716757361802056456785755215197,3565402728330794740662689600862,4753999269073820613670764811615,4753999269073820613670763238752,4575714142308998702820921644385,4575714142308998702819847902562,4753999269073820613668615755107,4912455596463820795851050587492,4912437462133768681051288769893,4892646137688395506226247964006,4120096588261364548656664417639,4971874301531059630702224676200,280485769175771770241790212776003835241,4971874301383395579727426819434,3446574990340905884941786944875,4892646137836059539611007260012,4734189810298395324043813131629,3644650234838908665829293299054,3644650234838908665829292250479,3307908780684086572791647114608,3307908780684086572792722691441,4496476307207549781085215987058,4496476307207441694694159095155,41216362206317068411627154429089140,3644649025913053013600563107189,40242687689799242252902669551703414,29856964829951874714095794441852279,37321971173552990736608852999279992,40242836246231324739633639013782905,3307929330356966659838521578874,41216391921713714539212265485669755,4753981135186490356633856152956,30506011848043778176238358955201917,40891843652658051479112226904380798,40891873368057206489992163032307071,40891873368057206489992155247580544,29856964829951874786206165306414465,30506011840789484866328297576568194,244597423605431251003163463579737822595,20991059112561842606942572185371934168990813159706311159961420392286750812042683036667739042011218901650982804172753244099973,30506011848043777960030392737830278,30506011848044368562144912617510280,2896650335649181557428597256690425469670794,30506011848043778176203183173145995,1225160758461483943025321675605075791975826,38944454997077481061004461380474259,303082807254490927556011996220332709268,2896563935180329289225474785376220488996245,305741587804228498985678562294759822744,3308021213146746178520291153306,203386082170886125924148074849304647067,1263261749083912920786357703147558789715357,29856974740727514964384231824332192,252563705030931376126233574522846287266,345595066740414468456295779262844568961350182687868191479559995765625714972069,81320599337386894543849952298259388102625490464554037447683731988031701965927257420821994125321733176705710921127,30994037638148929828591904504092072,1436854154298139629546716322587525752193271838808151465,366249468343028108293305653520233685140259164849361764491907299909017372558724669695804544853212740994334698139448806036295751085,674797538627334732431472216736068317476021348916393918477913240574343223515482459491341045273865829552151254815315375,7602057936872654852432700430013319804888357645171176871347,1269208223501768491333106138147081488740622198088406452,265862395022569459069324686621476656566,265862395022569459364706811967606887863,20852803128183545181594074632426937,303082807244587407241764982834264806843,305740289611161948329642283204863235517,303081428020921273522829946884962129342,36997413005813602061590891610772928,30830530399283615249872336041448898,345595066740414468456295779262844568961350184391630246117627966708198163158468,305740289611161949215212099532488086982,20517899856365303750058046561005811997043234247,789934597633484797217825727015686499771841836015422750569937671627,37484250253796940705012887048361420,3308021226281116220163967358413,244591987919657472651178308204752180686,38944762012251852933385782236812751,253903155390880393487528392234463106512,18912333322331181515754800965945748105815397842,4753999269073712500876392699351,38944762012252443301271329315493336,1377619888455541752046503282937878840874460,1408687486448392717994535940842890298997959374944479948064654346567520050454287363648023908866429154517044849340528473550011926418910,297767842154864438117377160821046515168,30506011845625926573037897893189089,93546765808631139827589280824605816992006398547431,674797538627334732431472216733581701279147408897055295649330049547593285702784509896847620631336289776253463022376424,36348613544294680118112756166530537,229802647526964341579240070130002527228732434635709304888027476850593650972145,676028851320972059906288569252376810787977952703243047957145121432537808927520904716982951905299453385280579604420082,82372746418955623667326692203054695812179316821356545763684928506778905214939113429428921561387586197386493531636,690804603644619989610893209289930665964882854929667590457625731459129954591832358696263301750881296750583065100785142,38944762046103104012139907586725367,92450505738058121484410518953303835804949174556156,37240900967143111301280301044536829,3763604910925408855148904453630,40891873363221060489695665292318207]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6014393237012870970026162641835204825913653168756606906098310259216641897933170064786169298881922567396944508406053147965222492305244901759193431792923870686773162255775796166878830609756824493113146820850651142777956790463138230469897133471116981946093470166820099020642342355830286298393198796525132738383452155318721474771087798664156752073805893567725826584085554424131589873335670142032813956516108254707975473938666059126093619977133717268415166011994151753038182595876151051303325007895298009717365016043599994760454922776088063238227303138945212130043410265158163476543504039534893097896206705868976556744831825489962626055359967724181944895259608864414944834300943794442461820891535192360330763287843441851776927842559303094707390982931243046421233957908158729752341992368875587637813918740470574091685211119604229270227265046604522039700904773447637644021952144829833611985379577667669421411579448340169069265561796163612493065654967563697923425350731728428329252108634751522953690763825152455962723775758146237161889199508290507762409008020382903535402964646571825593776643770740231823960948323984804871071286211708343786806388542644670099414167112197725444700836639422453186474592560211551371161845019871897593618889632324917667412251178432373325951159318503916066083684581724890620766984673535682658846237270814822000693414204898909871771745483489969835339048275941689464822974376207105381946636525464115948766894327989312566481661245233566910784847716994564231485047703003695245847888614719906516133723490874193358313824839221477162750692345078156445174698412256696229857643660757218757438708223490824846189033810823159276433706615124304346555873000644332794612590911591438370393529654773400429510430452508953448460833061699596464559968664271513423768081134631884305360279203617636170155652412741514784999339397825049687359878812540980800602060145710666254169593878350209297948721381950355239614967368073486238533174785657750599370234915610480843729320925051078408458047607341630043699703214093061832524145479403350047589096831455438225970241617877634047268961766539123642750011050859633587775756544022180456450596243746252326844643654102113006573973889761274091940204315428431072675389329252797560894440734715286962399167576731962702140951398132624960725007156668453841037442029326218207972614327752302495602269544549790994356820337104542386823650126867414039299756514971113147746262984218134677561737166189357112315445776377147755743776268173135312681946543235369377645822624800925129333039581394086633964870834344599538606905685671196685439636525180319167332512060285786128179615253567389827561183232631298578042493319733363340052067621031382039998813284993616411449228618693518625946214992883848018521926755630822117365972241179086643091297370177801036140975542121808156895087398073030700010345918781623467771316986870347690794459330460461148598939306713619422754986655634770403237885800412239731125886016275398762159568231271652006479700745828232871361899348956894225075354269900529300857297908981927717884372240408301263614190378254653325417134819220857630874345400517330733373617670707797620546121362312490607777586995610388585733554361781585534941114804620926045754500171087737789445234013269377971225768626489112412288148922686391628595391500547813213098714323582125630583299499581185131049056059192453759896822422945459860028107561424585247114412431393587447878122160117569771214115173915429659175261577747257723221827357822210223368272618782444190912945424057277536645396337532316253189895462346239269618811205354240911012687950753837273319981378861032274149906201130808789727027467903105783391294115046433267705711973818870521411541868240489670710407602377258836165210152256920943520956717959092484243928765509898068112741588611089580254952514602773788471309473962517566231565367512836456221918301415369060163507447289222393191812497211938549430925793179458089639059188434675416927528428780246294783999252668116613713424804919128387321173103411614962284336397939733229057696135514576984208267575635265065020386123102736671931541487481630010059540271242911039800584235326168004860844696922686338251061450808233524181969999715412437441461998605527416221407456258478329866663424366628545206082841643453961914986788037664258517263724727536061992722812089003095016180991013786740015375477039757919590)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [307072032922867508349105476205824906753,5527941436736179934889345309511683913979434694550204496174029844373910598377640309411830511524198542808758046627706541574,312791155337428341223734799691519939017293987341294162850650799632261480335324334793359822404427911445843964785169931,2562385144975169901408630596594806862641049181726616807665538788121196589747716219581779635271105730566625477344729601548,56692904446099824961986978998679688833049083526151536946345676092750770448736772449345192146561742700208817998906966123013451309755175756345242258913921053203994132,10544838505996790878585371873455051089480949450164382471701,101027169409789287469365254841690068507,84326733843337401075519962990055814499972416052581842217620046682395407079409228057662681231690704787479690581534,40891873368057206489985562741315103,36997412994932236559293681844327969,36997412994932088985341109347817001,41216391921715633288841700593538603,305742967057593103798700479629672977965,34238985495089327422093531833013806,37159860451945310204367207345002032,82973973315659673136365633548250961632392665168421927070068076206511793784360838833665497487443488653416195003954,20991059107636591832384303304734843749885574784799381117405155969641606505725077060705042447610826243147554804722403186415156,38944732330706457938591391767598646,92410119326851628853414531060903163260945409161815831854093879,30830530399282434370021246505752120,303084186616800300898129499820508059193,41964343434077515671583358318487119015909215471751606002810431728223852090,372203474559489802933572223882201470524,1377591306727119115234041018076734721627710,4991680133381362016668612302400,305742966938750860027394045231904462402,35038528731028451527803516647825211672974270867096593021205683231913768379991958609622146022383825310810474309852067707065925,1436883393340556095841543151692379885457696028344194641,281815159173344405303593612030386640466,20991059128571162261818950501245759640034962161998980210455812420634453900207935149242893160305288225322218716226945592432212,303082807254484882779267842521732224632,750417174471932852887339611943128886206245450067557647647022552792,1225163417241994066515198827903393179899665,29856974740725743986881163159967508,303082807254493345407687254275701085973,5031294214637899650934769096471,2613538739664294927456111094016683511912217,40891873368057206490011954241607450,3666789717468756055520180534594975302442822852179804280407148453795615,200728924837970407901520284693912000288,353595011675925481313622101479824365443,568963797515528647426164595915697150309625815023440254247583748085354666593614761178905939984135235934090,4991683760158820886940388956044,315254232085264226848120555383677889319159611622517440697736033647435728186646440763998675775520258317886990193891268,305741587804222453913786439643521488837,2373973971095984761285114265297955621312462,429101825153247811177069177091767681564493639484107583007856057036946300942082899440178073276525905358576955540765175796211995321059729122800770833440675813,31167012407938830165475895702145236443578885255096228344990974857877835695194201540303170235064009048035876021611175094962056618442521694577824502236156995945499721671360223215,28197583172139499112963651459200954102720876474733487986168050208170421662798737341720407045183765453128461071597005450061330273266504334912539429458933152225309360792176531455]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 132828820835590396146516098746168908714617036314911896823335131628462333355202620134119665235161353521485105962419395700411609402769816025511068458092891615875369758650093136972370023442141703425287515546575089411581385816854260479195362584962565613215532577359882850513537449542517361855650299599395267621190091315329808673147296694055966685227590295204225268324503862441112180599648285510047864227563092106097597723509956059890154989115322213008167767406304878290896415457967347536282378656391933214462131460250493677044031715572211667779226117733011510844925087347580074008852784420945555930593229976197243325927364344669409766112096278722133202167773022631041983481589137340433169442231428326242717674976692037899696512244078957186129635052308042663382427462463582651176297136052432967253895267057866333663598402252768261576462847369896262816561306414604826908640956393298675096626297416763511442454112151751121766029560548470513848111020241523362049429486787272989690281436324641088576076246157183437019155689460724273374321091745996433370616537470551550192940217536666565137133497115316525794430974737629352282696622402503546261408621472266693596247101832288241200662168986129281653089243808783784350915942082158111896474543816180136088662381781073479709727558921959446033391373351120253436878021959109579611415084876123046246690342894685572366668886401884548059285218125636065805311785304042134526522476518586453918603012600682954120530716491173468310896747199993159281573114272914736836604630734639804795342256959792684307901510210271369272926727264709192459916975548576597828974014616007526038547864821212175594884221866022660378190448422678245969619469699570372150259889663985215053953719483034113497074805562236815625447270014719009080724830469187200314285653604677676565327139255560063246907264495660993810690464938065981395153349425545990168695934035444378453591234293773593830977741092447118729223758912427466710946044783036832026665799199432061009510168378998397999051248887018464548517794091680023224535716779751358463722072348607756859324402106742120156287863193414536706424537063184772964590217680979600174431020231121794198830414893874281745415313761598249404706544695849809817850730595199113159784079054610751266810272814306037653549708803596373666856620653383219676267572184790106371095146939332809192510927243878352895645117382421613142009765540993694839633354155852522754294437552716613721426719447864088127323229549090435476389126308436613797858208086202336279514477823572193168179605107861190144118515760876712064601276768273476801492276431227428870444560737702392990013971452644648962829363424078075540137110995870863390228827993342769496736205120660265251997604782285888269611488391992977893727539836389876011371292306271247868924257400198016704655341364114905051727315546011876660564008291987880937651601842189108578660571374413540048316996144843709517803863912191778751720655661735479885038752752869378742258142473894701389600134)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [7413156490676992773652318755940502630261547381442117896323609817645284777435232190604808482875069990757832766,676028851320972059906288569252376810787977952703243036438412230328919870787185212886224599676098429076868912371570781,29856826164950110480508988338772103,16414829489969283978913743081716961676645406858,3044700021254004619758104996994138252679977007639782983467474381678526202108839201741869992358525992992417922825438060545305569499276,204326360589841833817961397481073646494980847986698302172799043040354059427024856506541980776390521729769749692643888834153523125344031316110,69453588563907305594014232899865374793655494997978546660814266329748021224512800142342105854323562676,297767842749079285079930038177964759222,30506011845625926573037906215737528,38944762046103104048166506657519802,41216391921714895419063365491628219,69453588563907305594014232899865374793655494997978540814807717006136348409773469277210027230593390829,5467043063247482092334091999470,303082807244587407241764982818158680308,171958756330810543266843707007504361419920882183386043672004204866845044456415902546638289079095389378155907525370097395180869878,36997412993724048717548217946085624,3723878398533350242383841368314,30830530399284353209722672281721083,41216391921714895220887385137387817,134470283546630348015702813886870229444198434118013,69453588563907305594014232899865374793655494997978538986904814279985355554798309688799976136655346130,2662012034555166818589751268542393709490477879213848280718107902027321485743069078025884774286821449409354027702829348933590558284287]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 16296235593246834526035244696968461215025277500736818488967575794514703013331308869495152367230616725603567069900294943993832305698103062018768236965952321389327545816335500247888167597972100118978693372556169382518308418222136368208499284378838737318724126352725827739314641267577224762158097953250874295693169222642641949947692826533887193881538201871314460941990150827852322605181198203452679672275501133073114737674385600974135841783172875988157861161038090301017214237807983976505751903119777241893097166240080669580631841767956476656558559430410728180016814253607043527393993380708259315058564566661440461090801538936054093491607478685514436439476454404391282917528491666320857714933498928432545383614219338377167106615644133350483736863683227173379508335383439329058208819832029392702995248686654690870876717669613304616341639771974902103565748346987454842264630996071371595651709202594649980145778580467043000795333097793243380433368026427917251728887964140872860874248604173936839182257201233091372101467060974027800043371871713423515252159107387762274727240176757734426368762310504189498049607234015003892374825678944829985949806183926698772381559814637655861349776033174217691687775871608232319598584960744298405433088728313119157543700050854053742038199414260359977383054721449344318867155457206659563373834950847280830024055949263717655028103557290977719254133637773098223393962071630036995448595295079633691416496589278420593002342495514909386554005570669455336773390723914465841828268729835682304027331141730151063820245839395820422461869986431933259178416543399714420278800271619714902873130489588617878043431814736690614209929379456101866870596538516855091142136745126438890483570883429867192429866249349671357674277007778495642048155388926456305966728588986219526838272997945135970061737147815054278428168051456276925912475242561566356699646415596790337963553211730005244213946249233997474449768862087586191313785560374376070456503062276703391539946057693713761770553518909732903599126418080959926584025799816259358879970614640196560376197413149758588968522622682180312239916879969772869305908694570454368442270163235169772462471770699156588377724089091001839326687653118734264049834893602334066733835655271300467664554888571938760529961334762657267434644507961223938855830400966941589574285621853963728552720701298315197280226038866270581130006639594635263366936890339310400169355654707314753163589852268280427582230516095179018600213825611121832258340684884456636058954846471284835263825924636229380791601936675301252899828770106332652799569906995119201507432662376884977459909454291927228931017616733705279747689515609524996368222063622007222276572241188885592927964921331627089187449750525206101809291604062392020396980987516476526332577543902457480194605452260046116483037150658343168025751168673151875665409607980)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [29856974723799896564157659196332555,40242836246231619437187652528806415,91720022577360308410196505783194714684869587343891,3308045405389407639757883120148,40242836246230734317731287641004566,38944762012251852897356984680978967,30830520495764334128664042811562521,40242836260739172444787531461335578,11330096293040006539402480719477573655202961947,253903156014802173877890101112394947100,38944762012252443247225932884711973,88431287059663199562113333663126607758584455469606,1034939117892732813243817557272740045661268557841096085911414555640183417738478618725966780969,156864157617870762744337563727712852522,446096283949101959950211629,2562385145576396802605294456222153964312894179548271976570095369496705645834515324076859941514827725272865753753018538542,19148843016445345784024781799430705,41297402677987046171928926058322483,2079974648880942740413629860555254989822516,2814900155290158316873581431276759979203125,180791640716103037802978328794078911031,615378959296248039395662394,3644641772358171363418626857534,29857420391886331842123347839523392,297762730957922875883280852911151651394,269415772397458143863466829732639541073837354066745924,40242836260739172444772137492322885,371664838839357824815993140167315242457173085150348010458484309459470700640565463445931986459071817196114053591765543539148167753,30506001942105612253966901412797004,371664838839357824815919743725552323638844081993696275858358349288316771813645275683117310012209930959763241056348889468075350606,204715715923878005484186006542571313743,200727545634048443732645679314963470929,3044563283066340295854652872514287181408880999411533546146357949704943479830043401818383035970187384422184837323493511332092295879255,204715715884256666982841400419165543001,303083537579696611560004540344373090906,40242687689799242252957645939317340,30506011840789780536655439535544925,30506011845625926573000522282572382,42090544034732784305106650597812284675208838649578489388957773101878115310218703653142405175797707336830546975329,30506011845625926572996116450417251,29856974738307892383735677410908773,1644360053834293268931615558167771929418343,180786690887019920529457664759905524328,36348613544294680117901649664580201,42090544034732784305106650597812284675208838649578493808331660897807661487437388242635896773861355379878386571883,354244615769565360657607717522465987186,360822198839260166544340010061036213304338512909269145529069212802733506272456290761492438979592466042544517148540812234122697332,42090544034732784305106650597812284675208838649578489388982293030531969531952437205576810123030755067964837436021,297767842154853557047076814216054708855,2308629782974481707271758689410057663421048,1041742300027648121659454734575142978405582151581571707,1708154090536852597520946979571300300130610831581067578884477444346933804677851568707928212084308368807665428818370733707990292077181,3723877189608053087101741963903,2562385144524213000421517127380310016005804089701195316635141544401326729551134481378687953933413502774990488993523669633,3723869935610413561348873788035,17082418175037298780506630432347677857610702586983555484193904158410226110606100653931183938837934058343009269491634744918265740537207433,29856964829951874786206165037914762,344805736732530969027433681697278236059310806217347021277853015114697670613546892150936046578473210526304861484587660,353584464694173729691511836379152718478,3763488853013491957046961412751,353584464743682867896637870471059151505,265862475865004573717246933364547754642,281816538377193826839723596556755278485,3723878398533908730527935535767,3644650234838872628229469379225,30506011848043778176200975827376794,353584951580955029456525739244800514716,22068856289649154070303106226592416,206045106139284562441307294615890336418,252563705030939839788697532302248221347,2901971894088090981360057610070732805610148,186104252313394660267135303733100157606,206045106198746787804854419809362549416,305741506674584039602324779197553580714,287035627364585074915766435255921340531836658839319764661681299104794053693399874708084231624659109564282252795786640523295562420,24503042582760059558288850816506549,134471621324560886053047340366745390212728973859512,5427436234807343818367428926137,8550731804208568873527441176513729462810886270274785328695471702813916532734258980420819202031590287574407866,30506011848044368562078928765491900,1502723302341950000475438147745099728807613035531868862,289786957275600183955413381805773593280,41216391921714895004714603023604417,344805736732530969027433681697278236059310806217346985074543214264248491613130691488385634327256229911455025447672518,5138005863614841834119464184303257406641703936716124192991002567203609562005912744815342587467662826982709961,36348613544294975356118543554845386,180789044280397931634582743388680100556,24502874167286566609022247913331406,29856964829951874786153388748282575,40242836246230733993472114470329040,22717804256813466701143979221195473,2504641069548526305335372002714241869421269,10986197228343682724466546440596937436988037650616274918104,303082807254493345260005092149665471193,3723877190198438993646545803994,305741993452420571576293064305409399518,2308629782568744379888528384419723834825439,353583896776796470836774495817057770209,20991079307323585645392306662954516002637818511558507082185291040879006131400722428062447151643112307917231958018002889317090,138078680223181404993361107762814778457564928741192744262036322262293084762268584976293933478167288550,41468604950067456088811,455767690506018993347861230,2703702151933648721566110948079,315254232085284388378856221970123669334667011994133895237646628079985577886147740221465058011866484403662719329344244,2693930422095688636439908981495,978837905920211383386554593359702751097856035699122942597786854522285023706860264580258003255937711839994,117846611018938544692774650839391029344856662925787850137632522521182636053891738473287788744461622014,7798464258163324787593984848095877076867001360701382361755687018977726790020247350451491783120603156354013952,36348583901434320983144962203851522,42090544034732784305106650597812284675208838649578489388957800041738153086238161552308299980990685961876928568096,568964344695422245558267990737414750227853754216724043856029053054172845155264272579726651616893698415429,344805736732530969027433681697278236059310806217347021277853039661566184505544637365964858107858324807826406610410311,38182550829008197893416101528400453673823622516368994488971648776286711323128093079723776638799734461027611417425,3724019842854803661932585556818,204715715923878001794891252588375317331,29857420400348812579478538015906644,30506011848043777960030392468413269,38182550829011752242679029777535507119629499279583538069054534439298194008811628748342686928165690702350289836913,38182550829008197893416101528400475909524804901400807220112255054989601394320487602287084409292304584323264256891,82372746414469571830034065209993837200392028915415710277611127221921849567020778326381769783432515794903010220943,61873784663385556775542581676646777300167836805636444274432989,2562387610757383719567065369569323695120993592309924760194932582371548829107548243833778278358007876109836580377046653951]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1656210962135056734239498603513101645550946994902628491743205415781157098272083752341053141725846132774486783805500078562597533684238980626520593366426055766121999099625682319951505145136781151803830358170824624330735806285581732924325212416334310333777165770320059689783066348361810927317741710603493840126935955407035431383218237217208617336915552085597462592441159338095667890593298112759670564876261615471238745888044597835419124562173377187608528328291701662196010634264200571557200171876720285900097737598376082555333237745652224574670466249008933569212452651941684832460267058317145139104540031025888609686103840127061269142587913566034711455632601983327686593382056024280304448410126411091749823228631873267345492903171682072641103995991904160153596025902040306746641049830259431556840605970629820688306251806939919220097979341810257745755636205849334194376835211275495621955552413732377340262427770890558641882581004958389754652596494492590753102014822507221733997634980666716920196534685316867636977242460705550786164746930161704821138255030033420509962496126166972847341967534018951233796871192798023479317353240730919496055851270986246279981919172499955612834086229293927093887706137580004227099739048045718331340939967916068092586719827053069310154069073134343755406568264421845466152040912253202075681059164515519037676054627889354616846302616857503318949590859007040786460392169216377761578318731182274878810124034236919325152962298397038119141365577517412136588998722021776133209103744807654656226702923269604986547079287585322208251497665950358012501282568373087062313007810903226419337544515625070732579454439105282732383978930804333921040578299658742826926372861321913030037981873921862266201915782077815544136724422076901256446738688122766434970792960417084334611981763854057965292459146815561306150375508314943472870649800526823722570561923767935495025556751777074743722681974759417713690721361788823586169456629393126459833442628661879952135712034906839782891652136332568482884349805894400223574679162451832899709358120809262842941520195300432346511581532837594852296052586910016166630024878867783597191024417131075088602978298262657907530066295539435920389966770720054493028593056492925152166438580537095442001523252197170151784102755291106144505235723838295544808121964174514029723816318452004580144308780524769090444603082639982770481096789272724600232940123731301399828709443005299784539396413567728139672577059759919351192773860886052205192207580303442132841875140921609868284280826426352724749832319533118167680954186272737187234238475617177694457346415606748653194017782158236788200795500259148597220921886578981468921328758554972030219016077512297593078101861816123948708247578759407078111235590767887769307712194956286637076475645442004476680788812960954762721159660505950981938101686418990736255715869833102676262718682743637353361147546399109888284182729524211634066171792072916308153739869531438787038262840618913348605459520032611984559594443643971028822721544426438756676491468517686314288634171131275567744370587314675743934693031759971000844329619917832883876705076545583625071080327775062365652901246986343504547366280074690939496626850183859683210071724576377600186968317067453153620266028)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [40242836246231324739686423089126414,40242836255903469238423998906768399,22068687851210498055109441380162576,3723877190198438969444136557585,380176407275923842260080016913642238292841713469856786,30506011840789485172573072236780570,5877966123618708124673483716254079953046857996860332274122132233690139,38944762012252443193167342312889372,77112011029056185399472003068812896149568267336910328239376266567045983392921879090135045520216227660872483445792,219332924006678526883104638174404877349,297767842154864438560044946779058641960,30505942510102213065038216379014186,249905005610828589575067463879359110188,204715715923878001794837172006498737198,180786691213873569667601768049503640623,2901971893439053865579837921443282954591323,3724019843740301400874963180662,40891873363218994328232227413597303,2902012441221918602205831558447426231934076,281812643986184034713948628240204831877,281812644075325390720066467934923660424,904040344814216246511890287541567807235314452946590857,38944732301690467236285229141335290,40891804034950016888066559675473342,20991079307324337179018794289587440636428791099407267300600941703237632464511612734950483826345020691596715084002973108510144,303082807343626238195071916825347628482,204715715834702797636819731746839633347,30506011848043777960023795668065732,40242806535669791468595893700566472,30506011848043777960028201499237833,4753999269073712395305290866122,11062503686205093260427672151650747025093369291,216672439516622949071969156922716822989,1034939117892732833146576800353329976493395757913975080180308057964507671030203546992145178063,30506011848043777960030401059364304,38944762046103104066176495039061458,30505982130228837633523022038736339,204715715884220399208234942742804602324,204715716399240931513455381269547982294,305741587804222453913786512211288923607,200727545178482882498184913062997466584,679722789401884042333007096748586269201656316325202099311406777249873938736919610817767828555726444007252083314105818,36997412985259796930533383787945435,35121160729592713817727816180919717370572229279964498862831566526790383725831835366346903627097466392903848575281548469837282,343610791803286033674377261040223231460,303084186616814807565170953410467601894,36997412994931793837440328041504232,4753995645838190642141626113513,2482854357028740152473468802026570443398634,4536115777825355249546074103275,54455112777958980427244,951960969014077732860593853527328744640376623574384118747390883506140602527138800326435178704553403063789,37159692092101738334143883918810606,8550731804208568873527441176528550850233262743289002414776583755019135090771460972617869772784603168168320495,19148456740462739592814643741040112,26286993318060046896774012997836273,23853123972656866553195402505592306,203386325559850936588295129537867521523,36835133924361464071286379633548788,36672854840491326993900825301065205,4912437462133696564074226687478,3644649027684030461684249828855,36347989618887069755918813199605240,36348613544293647046421249882332665,3644650234838854558846250687994,42090544034732784305106650597812284675208838649578489388982293030531969531952437205576810122735607162785484611067,42090544034732784305106650597812284675208838649578489388688041911140945709912926028238904088475226540735094431228,42090544034732784305106650597812284675208838649578489388957800041738153086238161552308299980252654067140521991677,41216362206318249093302270859582974,29856974723800044120025480812862975]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 448905204191659408105670279898321642679649904673759412591981101538825779930699505061024534416623692774059839465470243479492823113796633596435688907093778639206587261419710856778096809457918248867458895876906933293941957295066541000721288815107667733154979926569725658078664407452095637466327864451443441548563775966556268921276170868950167140056785159634979355443310008372074659860010723457169481041227983793506176977903579532346194499018023471534322251478272334609427918767707874733725003910836590344343135587597056600435772593766744820911205216516842405940092566069836827940608843139064513931092300661419409189768313509259801776462096305336143730388133458949909349940621357069184673704252544455142822054629142697478949595474656981340118639582881751027252900067543266532943661826727974717347698001673189005457074022986196019038874272592281368377368844450744255203535382510633658513617161856333559084609420351657143359944852994296304542227254795990629023140442714929226629841414842425689914162151851414101576266874435319447582221435600611818109811211806676853061405627896756471713217844969518502844795810598864843278073318693560696996500376697693940325851489136953300797379599417745642076676728661110876966034715662147766423047501299438968501595959307153532791637753083402052449964260926098671957088521779609294130561090851472042969473698589496911059876671649477126237714779936380999539850297235295671155531429126475806882601405731008444602727309507420071624278283735896442849376319778242306511334164050001435290216100464495324925134785581745405876515742143630505613267112981431373218483674416489922622414655326226199617276248745572599489701151818146630391531207745955826634855002852273115340580647753431939955083935482302325421610518220284893846109641566619679336785518826148927048228975714452727344201031913697349968093006993577715121838931593327080512920989015317286219392996976941481717368496812539232674802412959500241059308700065670620526852006932422621538248000664083704648417726043523185063214990035865920633815917732045561372227152124936999907120055008934974371081203661877936568471182108324607674231595879863703501471380177784235882532534062818272609997484801149911729008019751026803916517729865491502445367046628272576742859791339628728265925364968005680001755343427040079907781216165424419421991294586925385096873682086429511252526257214104065697712478693341121347844143586037956641431309650429768276952628818574565357224812708048452996005994831332657374878759863253307572912153988887898770920414914274765827855857625577026070077661843854836838281301902082768685241492163275095694102827684349385384643949137600869296747624104113083151064298507227333561186877006596308740560123065733218161333165774293557665396789298589676194082594747296541226688928876280164482916578534423693859111438847845157154822064391462312902184162357081141552023995247716780987046556218373532938432419025022309484336098372906565161500464664804455825229381320064318443647389219247492940415962297180251433009406057323682345043381207608011872200432754608071341543811213203756301364354358622758556736296119014267097712168075896497478724884)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [5199430377267353556949168987648,5239044458524485725745940962817,5239046876671308893378708741634,5556111869978225804651614346756,5199490834480320189646515674629,5556114288125048972284382125574,5437269626206829298261298421255,5397684562711358952885683887624,5318272621038750063339484913161,4991680133381109799695511461387,312791155465868750318029108425555903846788840276888669014100701844284406027891494999837091912476612511914049625234956,1666138785144305195157209197622216601214477,2693952182761000181303219723790,4912447133983047440458673823247,3723877190198438934259764469264,3723877190198438927662693785105,34400957528725801118401359754042898,3723869935315211555790528486931,16226640818596233474598515771612692,19473054507772880967357754018110997,2562385144975169901414099524503759137761961760736390867859613872591780803754729438339226079893686043326646515538864479766,312791155392476794605545727123389509599737448168201349481073524632575088437569965265960753858690543547957498022567447,265862475855098635551324661907005349400,30505982130228099313362727255842329,204715715923878000761675388690687991322,16414829489969284127477428128339126327112670747,1341088528850547207576482719795803471126791082954989084,44708187053592298375647662783231651018097981860922717264789966849212277298943142023850157354020648931840930570518766899273245,1287211731689061386545984753071077159515751818330381854,2562385147530659455788446106109101518558955342040891044606904128640326316631067790029988797071585531942111887298989760031,45367528243376085886427193609243599768169766739834019842950793558584310068775897274259025465671536609547457657248979995434528,904032306555553959089378686600246694100966922827079205,4277164151736871524390077715798976034298617049206127077783896878895702725649084185163198996468745317796299429663362620966,447606166683197760683615782468577704922341420401486074406953393704,119487049062525803636054027509729245368871539998957759464951850475990100803291270415705423627228913194,116206172975351285749495274169052813320841785852617940810313194566375171304492206530870153861694332459,55635704398676391730732,330041766593454182076882477,4660951425692861396422002755540781929198115789632738094717721191132710788394273202535555934671906564667973166,5538237673630682003736393752207084129766338981408422724672330664728237655963519360442565084209990917107878414024098029103,1796775313462710492229787414868481536007728,44045416305794837118104580830578318448437482926915686822054550475573745155297047182491044059537290891319427059554822232579634,254547866806943696446815586572105852627913692399614386024980308985861922020408865261164615834620919280415826912509570806754418227,4753999269073820613670762749494,69145754588289803814383651304293511253949550554337533329300644717071743961407773447712243687770800814477843471927,37159692092102476203906832300875320,13470597561009150968050791407281576260053540411,81320599337386894543821427826165463104931542389967673045862801056289277543026948781193052994795038227615579217468,309405621601275018423744031834766581426106224663329696858245243766698917600834,69453588510943372952316751291828522631635861715700108661945880807012123117466719810599894623497330280,371650791369757827897403420295773137633751057762842608741206041343809704329234154713420906459960872368293924322708312229102591633,37402674907395443577681513712721574,3027320103836071534897025903466636700098247,666178349808623174567803497740409911117040526869703244015206645614554348102921379159222817460430652533833990429318887,5279133646005376947520297606936,69296061313585962109265579229436802557408466960652367973549177730708577346495548858248223896120328318350690197276,44708187053592298540779563134750464182321443171273654277496691162512921861048404961788957396885598319710934256740689992851255,40242836246231324613532849448197957,244591987919674398055284643804702351175,8478221260739914251328528069418643010952535500647858023617039056631064733676345148180361178619722,303084186547469613035870263197219168076,76360514105272758267020817682276561537227964831354766586055025906760349379742032719006284007986097909927598202706,69453588510943374834484765391918188933769698872630856205058568905164956272288208190421298888239587155,666178349771873440103152059632468378896633173457308884495567476323097379504538723231421758984941158691601203656236884,8478221253777267206093353429178286456869596906244121510996902325359230248351079835901266931851093,82955771734,72151925796941502243122447248986808282918485628331535436570902707825268433507470276762672841781852013453778198359,8478221253777267406212842340770241891237685323772628371718058612618152608678820959633900201680728,8478221253777267495152022383395078369861161590289506094390650896892509593860944626211925621055321,8478221253777267495118550238694503079891361077768748188330919939437071794107156227010582601113434,8478229413857051953381595073121217523254347887370558686696762836659905723011838320153261523443547,8478221253777267495146594629212079173200681700367223848710028866361307692421595051961554693103452,8478221260740521350193210043284442881443450304544321969454459635516653192609891506783357541392222,8478229413857659052235421538621019000424302911422458141172939354483090379066685530255516030312287,8478221253777267406207414586587242694577205433850346126037436582086950707239471385383529273728864,69453588510943374591651140293322692153976467257393010702442997836434479098207801343742703296063840097,8440643870640544810857946681560525351118033471745018564997239950220224606617475902653008206206703674352312162,69145754588289803814383651304293615011803580364638188632612357876215051451876181303130367628606783913485163143011,69453588510943375198779652274263702149408118140173909639371187523583253685495626078299141376925867876,69453588510943375320166809835772833136649392664591694917865497226237038577438361195900383070135623525,69453588543536945830854666520167344725853569888087399845779044551472542037834340019551107218587885414,8478221253777267206093353429178286456065931724685395539452051410769173707514475140402231013121895,8478221253777267206093353429205251341456490298383531482090686458882899618188144928681904318816104,69145754588289803814383651303929364594511256163840789525082948081219600169553905142895652801780739360009186549609,69145754588289803814383651304293659475965847494057231283870601212371667107550292909106958780319042952126944878442,8478221258750742737331007042395184023379461064415836764555305730874484331934818792661922737135467,8478221258751106987748299366595981422486990474210832215837628007034719046761644837215398713728876,69453588510943374105954274462045671478082556085111916091180190152522565588001234512712694774322274157,69453588519092514114796363894924684046701720217336520682926473247696719467089173360557777731677429614,9101171472046152706334875215651694032381420813538434058414792390229633020525989725121570547514524744030461807,9321347339728346045440389003089810923978643534404372012275131138318885434255810406599092648216658513695448944,72151925796942049122553237874678414817109877134214527104226563339894781313212130882601506852823061811621508783985,8440643870640845192185503884595446480135336576220479078612040285495644721144495229789417081097433613632380786,60127351070435823495399717856244628863008247536732565526391100801122246906754018517152033064570345511444216389491,4842284993796554463340766742887160010329668404427078323985938513663861932411525510432919277595608527224789635365741895540,8440643870640544810857946681516054856471023886972930080215661130984608206803583523843510586111039599821299573,8440643871188158495342800525410065491301016892634165788830161441705928713634011636249175450945896774828662646,72151925796942049122553237874617750895578972381740100045585450846003525865483056938856126094873755801990818013047,8807603649746570026831110505928509234398898462137829894381956352281140692149365224353899437788270063557648248,69145754592773394393848224391504080199578375314448315334733903796270785438651854629096842723534986431703151648633,9321351819491303499389703042298954028759003000505606639158049712913114535235603133604861244445119246336368506,561516770812749880994642775884094678542151792220141467008617327971193241355704662718107298811471340037581660896731003,9321347339728346045431934386565114985548162098298088098278421307244992252436166489155862694879725646529011580,68544527687098608882681550279240799981978611434037477144177756131416926785346718593927752214973895861623677099901,10128658852009237443404006848006173038947159405724815672889096117395692372770578763290932244373554087673831294,9101175952356189843933504302383234244522685959387990642168685346780340843282931929623568450228621742274879359,74556833401701907201527711676839654036935929954246783200916662219625220573323587190428913843254781427742761131904,74556796699002082970295297766618818324591516393757617993733481855609585384458861061847109293634324933003345764225,568963797382029457682686297287965466680665872630343839548037060044261130464963904908071689337882015801218,561516770812731963036705353451902492255151014862549971755002854470044572771357597432259445050276793212467651480231811,40888090232352581692427236532256144117193593517879396279000577993794587458461909255880751263211226740760726577028,69145754588292264538206777696487076497147272038333969185337301145984878503108331440242648779953196641313710251909,69145754588289530408043053427803149966656013732569097680406942340947626932619584669962551484755522545181301776262,74556833401701907201503267245123640203900708605985870662984044598901229338315953505036661267657621387268560363399,4720988349834021038698078231690059306913368746073561649700067324319741056173557146275533996337681556427923081688399323016,69145754588291170846086640687049926893574354986505235829285643386550477782170845091102980288696884065760289333129,69145754588289803814383651304293652065272136305820724175155921155768584946135139441070025626468367664002084478859,68544527687103256957353854477310326230516871263206876770991546679289675038116462562436321036693371111129378561932,523346077346693185235974433724367319323409294792201198127587623021344851097508358112883402221014845037011400998887309,492563259969010266074314488678853322882173350463068559041548044747705498773904491355412785651274395754498539902836622,4599945386498047045265816299654963717492294923501008074959858894867221489039523779715854224872790702314229345774009950095,4852118226154733157011365818781637381056343131102905544381301295757099833397044229129878817614758984505805041431847477136,1137859782681682864387399245980472448335371854899017212885368769503360722314275751074617045748210278178705,38095912586682599727561982711237956545432026425484797675416990078634476916825552635247605836853175306996560904611099083644818,69296061318070919954089334234818146296399101610169309386268824792626442451963088203149068440414110151201639210899,72151889094241677377785173861647273363918970521695063933723303107987388996979231576413543485427977253533908049812,68544527687098608882681550775835468843748322342115371498582841016068751702333214275228896722609451715459178143637,72151925796942049122610275877208740033442832048998191275817407688714445185594070951404933435055143691279814205334,4650628680044503559321019032744064500175591435894089193557330956604209105176911574219707332227873096748621846855970561986,306417559891975109322198797052811157444,68544527687098608882681549284290740666643907674941780675867087143606633634169773277099095583617475509568581771205,567703696294495064760777602989491185838416207598055124776732901953207003242077412699569377620210149342356817534099398,15386816557235698170064884544809827815543267281158106025750826036644651681031420501487220034740167,102286270408,1032591779732535722444527656072898110725840183659306093945406804579795676680484226724220096697936700874706,44295400288901085158065381544288372677686240303828063214479676899556930876408761806009619766100593070971572404832928048193510,18664309637067501653889841267350060634442158701267437334675616811690490471460143782323225854979318246681138195723616489281845607608703843942510672080333072940151388519338912541667726827519]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1169661807559596935548091976625663527415126545397455580041276471158047778586921910640439476336333707465022574310433470114834316277487148562017766714972421338076362757131525481490036339420024537476370072754271258321107999123559122455512015205569023914030236416766131606480994019408197339052986045350469155914309169430294658209221778806869755333800216347858520015656155338455570012238675009936062720622751672925768102342553588168048681734048309970583138482127858560935239107752796897316802676820125447697155764887226349278857594670224236616407409507588553913361732687162367349138834192418205691172372538088337269179213004141966634371698101517535213482409541339348767650020090376214574386883811131029484945487059365922143906042204278896434009418935257131994424512373543498764320695898928045539291181839842887040237784354404572486497804894589985874529713043327616912014603476355748697418905282185322377729738316368286919117050459223040392256886140915338465249984836931678917499432191872152973499995696681681286854401118872740543622787699196739964118510927564428926542892670322604164747683518811436985337991781185400705388416621535000182018272879754365583061743703471373526482664470024331752091523069031036605465518422630051464173436784870983450116716492280472970305644354803664693945106045270504825995488947773824757016357797203436310592534253184079283969010972166240592879826046140743280771312344019165511808615941697425730670620080157836513886400912593249822354124675734958792013619810433056165362634372191990969194293791265059565514269344111270662288772921712537871590306922204592758342085253685914560086681187864685118952013487468121659228721281049625757308509734481618281288169167486637772583490882532097482984304061253759358068987685598158189131533120762504932214971827537360622605966297597386394784506217480734503899517431001433815949673186747353301731952048193633743365477328530188511212427461899209937471748132656761385034943528960034375977116907018313167272334888877235700395616356207060540511174786768757374863378299189568370470551188749732635033862006563983553562753832585476192342656373326305926894493572410324654683828652116780979462956340714398073086086741188825625693111759586638736196827639552034308021297581002119364211680087470818426599458734102485988960644032012644739177163758583233232559496430402295326037113578647592447871904944229787706122281180794550534176130190342268605543727132822700941843814381661667063878118969459613249320223807116267758160425792497546670267763852535943553074473345638121391532863017005441883010927115159134932063754596340889354772938236809933369625800300101688252211971135512828901501322366398557952289529217119975003580571554168890157632564183091424170252002820236847957602409855819794361912973406010788751891396132157348193793248458464711953994520528885180536767520835792017930419615597015376823974144732596389212752127548767171783671567678864113213586869832044027045701043901490082648993600952595968593077574949497962527196817436838882891121400807451551692394428378841784787579378278402519628627724106819192503176713810410319686216709952619741905287157765261082930990781481027638670788325405968749283169690122985869674849881181620956635870135362858403801671778709873136339957141083233473372505003294698257521967324115070886520979779148695270740332425901491265971527241382328765754224445180537887512298249155201504227096126443215859871637399042894466223068266)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [38096477457540976717902747860524884656642480700522731681640332176252634839993345588931840107280988466930874417727361201053755,75439317052,281815159004974887521045105129060311102,30506001937268728167679700815880255,69298171339037375328401621896820054877496995129139487328274805679178356332271182908753450044530639270679744192700,36997413005813602061590875504648431,2510172651528367620897641318420469203607909,567690619609394180057364714358045846628624650826384839622946100169662256706110286149151330099114662705875517112951252,4753999269073784576062616740309,4083911118723241456038310489792619516132871802843015359058486754906498713288437453015359560652137744487531140017151731201897370922456183149324611237846445830107887998968319]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 14688622515017956956171594837553090721406429911070855311366367190463898039313071180304897517547929855608247376949271482671224781809861888201596999264129498247573107255950528795826977858126765130259878934034213673317094841126235155336427099567502349491013951167668073374755829017379592147928587147401720208034143670424857177837170222831810535683971007475190746126831543157092442760764836173502833186893962278007111781360271371499491296401444644859949475069147993852246605068262172968970142599109612676867644913143308991356289870979394115799066946789522981845374312986745330776962743469893674282826022776680051583985384296595350662681856114836721949213321087831723412991030189502330274741194350975545446692600334074555851736039410335312921607887954696744582386439655883536671682936779779015558874526497319957179950490654804188081224694313660695614697361503385084238793593224185793250130741966909605773545852330920474141935577384921842483387486828252530710105883255980185887192551824712622741346450093047315880771383020202368949122951856509579659314384590079322041997989057145479253176300064652039807196864614022278074696529655160923931759974673393805647869900021006256894912042880597513228298053365646794054558461546577678561511760020906688240264364543019819649306183723621305774047238893453321220554295418573023335286485645156007325345629171249324250898299195042377034929034547804389644467787100800590826593030469024501791135725513633872411938983735822739910511222123414992455829010121902034490066620403006212656013640564784848010465262970236740155697285091178281555157409488604131670405147490240842681071908472670554145737056786530647167336145246233572894185164307294158780421208298360390184421965049953688488199771573944674212078651949491523022890197624121061122725033950340523303550482782534518241717583352573182233169710764275389244365938564291267924315426443968160662958816159059613734072044538112022189851433480029982375306622644701563908422636679079739530285706589320988979422322502592072927063756528213563646092998068519603115096648416835288980435725269574986545880313448571328735410129231659562493115739600205952653958033669076585277471321078956150457380584124619386208954546222030164195376614840829758685654470577273442505658182940800853338127143619616445933490635422729874492879849251528789549351545688542851102834676336403645934069105791414780114815123679288221182948213350593727229354299634649184433368909713446079095498724214548829687118776038914570744903471734610216666181755964199659497402364588095663016701566282393075044499281400590638586344040827692707269537432527161142201988501111246697197119590226679689596921855400317546471033106206745991105196673261662282552265581857022756815919988521462252653869289748077827175481880)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [40242806535669791468595893162779241,2046402193017340862119312528782241261579424880649901891382511182068798116441694313895630100942457441600538279528196085147894791905905,253903155390880393487528392232583799410,30506011840789780320482649636119155,324960408344543297455882735675255530963749489360894225668105346906861191808633223030500764128179264366947839345643239288638382760,904032306555553959090758058831274533177857505946247850,74556833401701907201503267245123595739738110138799251063786821822840691762453140496508548215799278016938058556075,4912451969686127687807693791918,36997412993723310739679069849526961,30505942508893287263437985714709171,3724019842854713532756574118584,30506011848043777960028193713595167,8367251914929029404624212559065630009173210899559931315540075536420254564074965089578527445764229336781661008,101209383777,656327848222774820299514842489038682705722494824464422793009408991566229369030512884879676904940094196582427996038035,40242806535669791468611287131792338,30506001937269170889537469845119955,2824648595312893698272736720464103309797874124532506501729012104740200039075581667603319392211820432779876431402377520091,245254249009441989503436410473100354525,245256683492843125474923215834355016670,24989711464845308805800154712646623,74556833401701907201503267245123647614594419794222377771527085154927331947594972106032759792942997893708857320416,492563259969010266074114239894235737561948817178115163530804041198734562576721956204679452551982460702933887207187426,5538028350021403114752316126250579539163505531526966157273010779391273946439620886678602301039991647010529444999590945763,1878273505521935811775498601661355934514558994281995310011071227526863604209157084034946409467,1137859782681682866874015428019454666015509686439887682907371609976551680991648594842088762084809540477949,1556484484170266104571136836969356131110045609274981987264563708258504817043548473004826895358,42090544034732784305106650597812284675210826406452845244967523572056922714408054800891504443988274135503781078015]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 170726799867713800880462112931443313530381585831101438928268531472840522885207607960629490313561444880651134358602330856417761642459267236481913743713097832472575198271662681519289289496065788529071931545041947324994358028856827693287234562678687764806493177199751731472291163257554380052189433260493752279618265382062923716401406281295161994390119353379759261684810660975635855006153489781080556319208627944020137720350853411201656314229491546632171270367583747451747104361492446255019941764644793952175666139907480370063324915930744709843406088203222067191376385299086895466203347282268710551548507547151199431762182954233361717257734748866919941511216197043313057162610138425659007802683439299305917557573223215122920796661967671295814530203754229156568165626838007836891107262908916076719532730027412000757252571372428839215669096478560802150775343899830090462058246833944389898499436989381581584791625596249924845960618825175872721142376098796247045654258992687851844758029586454247535153591065242129243411510947216687528772796861195872389849898549522748139957998309561942469779112542853299473783359178635280290021918259643887663229801748628916624254087336302710093632357113777525938536533810058271700934231163475797801152560257529824734394820350326004349282271094061004778611715990701613582057290054539797212648619259213858577738375553661294388178470702406098522261649943259232245136853079207106083265979463878364485684514387651690393839901595182943858991489434291483070821309657649615620004280821045909157914437339984626750164360386683537388058947746346788310992703592176784852448174712217682565737673373178713920149136420607386117413578820189925297471760663458222803580684523689216544357228641226698043433790096938988729312448804703134554424585837390398231095648106083429765323426753087816059433344417572751383807426523574668374757724224648719198226604798100331355427339457875752718505090855985734658229202420893294139337893147990517380965750095849851241598003976165984064736174985724344797677513777894456469301584941294788009511369571853598334720492218788986853196699204647853443274021862037805448698071094876902428988746805276354399023460483160430913504767787336612119469745262567609715114061227995194506968541678384848513665954593309504638047726818121598211073432226525137549626129426627019766057063578418311485547657505540605392558904550958779538786967684467478962088894327800754263003863814058756436682100768980009129973459699105414395264995320569235064257672639337969025607933434075773387366672840832347665220574727773078595338758576272583868301306017187818885611497199833605281118269469884462220671853963697956097606990275594767906839422403706885140161172160519422172975784542981212656744138442288833647850703440211054312339939502624385560501276265739642191194385833376170300521813872502684355020529888455918680256589927009138282049099682474612525446216956719360080371694741770484155245185695072949284559877993939011522873794863714176)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [666178349771873440103152059632468378896633173457308876267843822461534794945250065183126588745946555149479037808780288,150883037255315317555635079811276481539,2562387610757053458006655055005471933830448801083706604300394672029483917570864515647919911139996097991877043637425644548,366309541181893057318069255,612000591251842230457659694450390650005221777042410297376886695324795406664755274162755019838817955799081221519156236,171958839053580244383196608020847309408441746184156816114550854005000812885018220583779155058217731832462972348295906302755972115,568963797081648130125786848845408986674311605744029642913021276348422611851808955339930761441147831297044,4660951428153585317342534815532925863486124777251638989711674306817752502108727559069116159193296224997450773,4660951428153585317342534451282508571161923979852531460301879311366470179832567324354289333148742749020857366,4660951428153585317342534815577390025753254196294290247955010463433408176220333535660267871452334866779186199,568963797382029457682989883766538003977416081204543257713356551768537138871136091748805652171087111365656,4660951428153585317342534815429168009456314476596335677998515163510262033700872140945175323210197217677779993,591098637473604285425969781575335720098217709328278332619687833525294706055456258966374111759396354746692059334288410,568963797081648130125786804374914339664726833655544861334202040732022797959430145842310665777073300284443,568964344695332614979630698385549169657732494891253475834512762052529628387542551507175500634248307647516,4660955911744164781915622025998113638281074587378341111257594362551739277782053525544211087395814442985956381,4660951430614309140468927008994411207177798473032191714654944076644803734258864671350267505606024053544559646,4660951429520617020331917571844807634260746644298835662997184642244082796772515531681776249293448500123640864,4660951428153585317342534815569979332042065959787181533274953860351246761066865498727114020777046741918786593,72151925796941501508868752523511336287827645852471529337255450626978985667223430804929769301435999758784680535076,38944762012252443229207136328721453,8825951638126876824807568609765358296648244346778899034452648605638929826611710523004421050069776877372941359,9119519460973605978293753684364025425070204665392439018291059977080455954751036578437383424867872965251933233,568963797382029457683414894461568360529335263256437666437713442307799191045948210443495773202602891781171,16458891953818143569227199245614054489710502994,11330096293705026225103510946061609143865779302,8807608129509460633406829899174347901211495069302629617503939527638739305763244091068741554825804783133238376,1137859782681682855932782573056184789029124213173890167777225813063005384913869214446511951366771303359593,5124615113584067696737406779035934641404308810476148997906691863671881015201499729718219992696100234322004646653746848874,56670296388592740983966772777412623158369330954320767549165758756421471138217942267306353840020192135876815463533,1220730338142261620178024610361504886625872738296699245676668366239021021547941706053709512999259741463670,1005714842826414294133696355622594390062510893961456608337335376956062816400533010536996817896894405649528,343907098709855287348382622319271229088689929860689573588071563930456625679182099803668965509206743176118526428698932544989668473,72151925796941501508868753020773901348200789915570079842203258541733074297245861890335119683218038544606878082170,315254232085248548634925375944826331932539425251531329388312801643713268626477538971597888781425647503070448127681733,103857689066296004630471642159455221472124500695698817558062278,69453588510943374834484751821980591728034802569911270030462205313892539549760978892072671023015765192,136925088326930760595301629074065335498,718432559876809270250776939528722333144594065851163855,9188691116784122632900050044040549651871704273,9321347339728346045431934386416891160331300594746724003736820507279293124435621620144658661580870772974527698,568963797081648130125786848832743674774272403624473571647227054264935011190286745017190675188344428799188,568963797081648130125786700610726936068843580474506896346382462856796056213607856063969206496491330446550,304680891188065929563776216,11062476417750070973776519648463645244236801243,1372178022468614138323484671484165569651933,76360514105272758266931187104367829310020734132028346420885417388987828408387441109165685589921356424466955085026,2582562669543299824813062303762158477985224733062730691749959459737331489970889878978736652627801164085455663370709607657,38182514092714936693136637053811178593842608232216210600849200447380667354885808038140216483830278994208330196202,3451287888757581910480808815099856194811757364648371953145892693386487,676028851321005657445354193301458160675392960947728736697801610132519930132477721671675460923888073063632899697386745,5546274849882225553863759471866,319035490661869588472099898061600171264,11630828275539237178151174236002278565433723865232330021160214432224082894245208122712217987774962609770097032753012351730440682692781325,18905196562513735385515804513969522,3654655306988344917686420809077,19473212919364259627055729905280375,304683694895105715256173951,3772274711225219731748726348953931574150486809492960741554317045228816781523068307,15543233657573553301055623756364678729617004404947928960891207434234168462051410093502,904020616728091713417119000205672222551306430868661696,315254232085248548634925347420851561243950613430342910159551397681877332458681914991504519685353116482781172297999858,21156353386433381256538590790218710782273352548519916155101523722490016287836695293834887351848416473591982570814685101270517,38182550829008197893448694104021805451203917647383544539548496222405574121506305165450290710511849633699193791991,455768723667826499756598777,20991059103942352899450828562757321843427180452177911136360486849522766583744502420304100939770943666425596634610824846091773,11630828276216158621324728348912228235348071844588597417472401537711888991909522271682982130404237600830392887230429405502161866872432127]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2501489115876967787643709783005191491118613632783350632367898312436517156282342124835831479172535200821867392575198369649736159049592855164999247820713370959154467170534537794100406844686607359660653834972980629127560455795929244539381852710266769039564163909470031167396816551590037381021327649929284484388807514598914166507178345935895337166367425502178738415350199544147585483882114993270891772911540694072604219076161983152127080447399881353903649274242727304081421038836458425906882457622126709428593684932454182237945202890557444426716841941913142166433727698261957227595151627354633106163655583715109661512008368732670889499576809580014137526844688339893678977323950638178334965413776718492047715710180555245573098239014680780067004729436771688894563430463721046514970174168483432061833213110234257373210654680863404232662063799648113080781781377027371893482410843320585458918253147181159037329195113479916507056383887051807596495754491077995762472456421263248530324610523438389859933744921130791606196452314922052210028154864101073234911986896805688754971524993270442932162338814552395310532681553225751041213432812140519449259903968336138266234526291790631199085080047976864221479959723535533075492588608195121605907165467419534324144277363645781574846641390992179613905724601679265644143616006900170112385920550632493424678001672712778788739621412019929617498834097874827181202597850263028963014726615541043753244790829977245464977134399245107829809061974424945346086943624317551696869004159577313974780369920997567936238958718657534165776610246792022665744322305593709728832291913867414904152025894089469568100493798661500115939410849420237573370943771892808137245804824719349433521939348086425781523981057321522022184677392142749673758048796851073006794708626843228043513452184588110110892809643284774326888963093570596305627383323575847859071936859077881250642278603235536324589247442192022907467981459256291734651208752066597648150777704634602538463798330174756465870901503256826124851248308837327055802183846717644086789659976679506088160547445868121566433375621136378479252624576807356461436606839249951293420598674970053443715810741809889517893205329249154473796130163109523010618669799258085364792881594921622816016622499233180136724520436535636077674747264223513220407421972412849753631499957545712296324836205015268635785516744367283141825598534081266327719189338278959512432476691546827025301274920930950521072040496072605242465719034195021602522550508822754386775426423836523105731943848954153094552973573497301754008683640934026674786476089478452302131140005918173219628461612179865813193576158435522666065404444529897447018428560517230949654171059472328862391898196403624620877830746579854010313628216361653404696797157512440064927098131578946343166107406816651743834031341259335499327890244165316687108360189188792768392651640169130393578410509729981557006327856216471341123250314996080343673400459629722742807856626372878788340930564845311182983017243449211034413123001389187625834965942615169848210)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1419778842311542784447312884244977062736614945288220028217118426502289482575717630551289969399087927212301609448965365594736000345709,4660951425692861327158303347365144636607373141401725379648238683249551220317613876957209302735186512251561604,356903071761135192403415331643026679462,21156353386433381256538595985573352186555277162174955756030825032336732417654485339476459506383496355410158366893594206381796,189059384802279154045818258013585993974351827728991707394095899109149322135071260204114778413082119334273387778737940145504158466309498185468,11196291815866810011953496488812623233258989312,30506011848044368562120718799251241,30831451429092023647883590702606122,1269208222119133182712652646462102258625907199952824107,89998927832279151373718771348941664244800561526217110967297836,4660951428153585317342534815577390025753254212749938717172811852587089042381095734322935608708713506830133037,24989711411647997950219589423769392,38182514092714936693026619702650803312699266619336815965050447911559178755821430783794170002950032715950963402545,25151990495518135063633940775216946,30506011840787713978833449515788085,2357306247030429951114795394872,129132439353,140912934930180958468654495019331004220,40288013329350044788541,30506011848044368562083334866085694,37682752606189445923611184169170004700024995767505521156903705666064322317507455989363381091572180756059090497077551785158464,4842280038484434854527166989523271956252191945425718549087825139236301458546294675764196527163246104298358585082607937348,2662075681684918090037871168607340740393278001851325304979635050851707121366534257262029364540509468345208254461551755018105136457543,4660466868015305273742179612583101234264032555777590818448717868349312251179793120490139652275619280040872783366102034248,324960410361928477787826070386638273973785336897745753713584911402579026563488158625537602396022237682242476934583122989166995273,13069553010992042246355860416995210182237063697913593571149,103857689066296004630471642159455221475751278154542705082181454,4660951431707867745104981817180252402316317379857537504679211556327428609068437022189152457038685818448881488,4660951425692861400501545749536773979644134542330453330647808139765497827079513117510717332811154697966692177,170160007765131021913370832500750034773,2582562669242631341450498846343057693594453643138951608096317336445585943841573784619127966266972193236797694698330367831,38483182627593543565696197645326518313353117015449053146102916124808526577230029633818909466550781922349617882970,315254232085246308890183251110514838022995067412339299864310434728555139435754832577822908883219659087915742933395293,84176463820743527802545031488056465833399510540791109099394682310842888125949513638840745755886620877327874238303,38483182627593543565696198640337286031569874808010982799124431695804651263879730517592405035648856462814909409122,38944762012252443229196140943812451,6917760789623137327144381442555251850386881220009859319966523285695980363551994905677045146486839860336371560,171958756229932787463446199465902323051930856183290364549307456709832279465963697926335075852355120128835721925460334324605888462,552897581957250511639241162814202988815665827559639102284061386175594189495929326097437351442957891942639583283488753,1882509806677494391373011722157024306730518480129036737096520335264336399462639611,72302195819536742047304712269817700515227730325940496698243348135786773718586586531437958255666457299975147726844,1408686130622429224571355971516150011651656850687914293491557745287988964143494365095761793438255870849481292187875709683235488376829,94535325986354890039432768960962014860477538711744045174384037798680401682120618755343337970878270138274859478704346337036726278593328556031]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 49885073828171972014824861271307343903274774105423392960610062258577205906784613908866898401609882900475873190658220241051560118670704961535232707894998477967854077797423955206076262327149089160725219758334556069513382379145802427923045064703586532680176520012484307324932617656193897259606338529786959777423024381095006715789587496498828354420826985910805577321946511350576468342415677609428639496798929549468952736564321641772455309123500759733158896407806035790476074894030797377034262240347737480875641932979280751860239056822648546410309071568945697670419170931715408996120932598001664695775680229834092788785697620814518405946242481080748092865454180057829730887778651921010264898499931590995696967355528619681907941654053092652556983692503566278512758181749861087112575205099214553042664360178089709642461353061106957299240940181599874933806343605692534955075328548223546165227181258261242729716095273913478479308780573129185484795047707106264026246298616335441657210281070462374943045134579252555289981752271161035586015101316868073590388692478164884667262334983587138606105077692203406845899534619846935792746883837059190741878380392846915206376127399634619624909222871853097121903880385098928029030882219658359475854911024621632512828793295967645222544241287734023727232935538557656829364017913908872212767466746035213883467514825153750333666253440188121153935965203769633768773439118679508689531579939493823174537893591427662882887418375882328491485541019561360715921733364995207754466111964183613981912166745386954630236890762298898089316673057159247918719643612430253300831811527905002713444042062709216453550021329304831518453350220410350009294501899429008872018044162242001189516367095415554460122799070537140122305246527329610329858390997747413637098533101608202960460048755862161254205969644418445045371549526308487509527666861589718476530676146019455761333784575121484939024776000008956128119279436156600337002168345176985118753827832682982029071739340446207025070096206341900918417552614632695626524694433981171982075981351560193668052890127241693088014141573823037460699115537849483087128152045876234223705906631370697773291174728466613734719135688051071433265641967806591001479320652467446063405867222396322305401924521707754458099500542718790097509916737310733301247600906973153429966331942563368549975645138800290132367483983264078802713689736428580765772685170318177764244532076494754084659883099657398502516154459903568156644380058717201141051110025506416260171205785867382504628139815768634245038484181945484182028909279732454592029731229251775626274719507755657965398904190124014829505811992591717604343739221783107961208640077032042733187587170136628903777854395495928726398026273189998015691357064137195445097020280397043749048606427627058871160038689133767537667280851680339146249023595165012539290698178629660004185528819426509134851443859242891774541146777159361534151351152380130037658030512524834413161535882328098248693)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [157799504936670152367734639511390373191683756894301841100657806386886606156047476353349183139019484831283873709661560036966796000392133060616,20991059110099217219658959895740029669425153342686812078772882899149448176997521719523324688926964695438457544700616471848970,2047280961558776777804144272814706128627733,51427535058806452598060185075137715137473663464310579783313436,2582562669242337762428381426753515665335788204845531840085516577410343093982274412605280640316954395945031343147904509987,1365860270508485363999800444077412378853594592356399133342600851338403901330641904733153336126630849947331449071354279761236546691365652517726269,20991059103942352899426188909802744387976994806930271628800452776061890329324157878671352561443572676845581503980722729363519,20991079307321330952694495772689380138411288960095259565706294616359520130124711533594617593340520944815718046253576118970434,1882509815954155924983526183528272868379686938131864635932121586646406968596047950,3016220640196466693281465321116433205004796397453356148851,2085237168937293534889003635315897791141577855145987677985099031233034845425415993166339182945526783673849256083109619465903163943064,95279745227659230070243993000091030345841768288921593328941600329587343795735876872309738619159631865630625379581469762486309060964901824670,254547866806943696446815586580308109623965353456019680003781484953383485208633071524195940581795059752359806258588699924824696992,2562385145275783352007509539356796346392080338165290617290937835925975203927650677248889255819733158159025650492757878960,2562385145275783352008603431746091316753077893569177007669277143859049382347489374482611477034489925896630077110507120822,69453588510943375259495458613023346519886197298262868455054769693607173118178036701917406235314989248,31072192918286208363740442635105691289703355725585239081502307629362514491893548553485443038032624260729185405367900205852867,690804603644631188882217803169679537334445883736676034034508282501293177864837646103954999620867808723579599996430542,38182514079275919992080821021615264863087711256227670717258236301046795668324284248114217517127665815260418386135,273497201143958008278215347483792611417613853968671840819571825788854830189182561883499208324739869974137520883803359525428373730,173312846941661027940870543227726964656847928270511532267059450994792095396684209638932744439017501964396060061904199167141587194,173312846961858250054603625806446090493383482545189086541558175571287374614074834264545913873989255554609300763240643008049293619,315254232103636854335303702957016579521581902726133253000045276420733532951278912383867981992899162296883475466266962,4697654129344914986046897244436526075370788561428863780655665125005420568974435469277800968869624694790269277,312791155575956683885419066227118056573561075433470427404555179833944631343601864207940354847086153627475891676359019,20991059110099217219654479039491014266400927069190460479857583087884540824811969647779964636433880428542881884511319089064343,5013508843535256695008771060369092587052402993603422130671409958482467789405468088481814153357224564727128945404699322795,315254232085246308890183251110514838022991448909550633733203448135273618518579019622730362169468993640494608423168434,344805736732530969027433681697278236059310806217347021277853015114697670613541440986519605212197960094755787995457971,3723877190198438932060203428278,1292693544441224072938807008032718822620684608076436740369071079890261597364726489050855612650629718257903215158559687056745206071328136488921528,312791155337428343410952149676598033040441071084167761569990086609141260930791822313230910471697941770315253279730117,11988807127502270611697869875252722699394479512067928700507659688514202911222329556409762023983675861578564512568863421288634820665030821575091399110,4599945386497735098097067879326250512372295613595660876685965684030955056017269116389416437720324296661369373084140808650,1419778842146087140891611380020165344648014664652677839438463026814879039615568255152179755384706126156093110134661135473614505748961,1292693544441201888196482106349670803670547769334768877095394412814567602988911196430724490648331042853655231321244390409176075815618993820117502,2482865656764946907201543407013756324293119]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 78889376107646812720413969976182233147235611380530950592153281271880360632708891058635494098558442726922440820890749643809827740089105113897582611846692863210398108437393662827427226360602213798033943822290478481426456168594578579025440079078690755974024780581662917198418092864988038270312863473826475954512636398217467646228491425240830869314773504531888678838089090412804830339990550821909674155117889313205090701482486145677514541105367688719761591965646225847919223076087943091412562197653839598766083309354304520317632461920074725524000682596289378500204368911314757729780204181502128130988198543675787500418652253510035254182329171851465198166798746679361072799730989836350525420429867530898100057061640954048970221178181437049656683717456930788430783328646270488202687652159851168327854434369285562033235748118712239315730814107098201842647329637229240632157036682691154010620428681157033074275614105967144648012602023996874446103097591784264200566389736201592518560440445459559746973652047940372606860844100521345798514136510574642359993768834731462071954071993178122047198260685411919159863124998977748738612621601168234263258697619484066324553374463784868046294952971967628607970465603191854567183264674261767602144648746447085126858863314496400564411557151475543796425224930314280455296821863906992874024758383889167166636297934107105423931932525778933667491859588828348697989551114719560792529916517363006692199226140480401546649745300638992230547755097624944949535371759072384209107921342038246975586180539540292061970145217300031235215472633910094991966022608813410374492210618821125240459768014491767387604381887505127069931763784802376855275886611423766921019722758474715018132393166107033277098805759447260857210738304788004191839356420241676652566927652200131511198876261416174027806761605639556534890364624297378742116687025457306373239433143169441592669088595669289778567595969018522270919449776009371819003440340437904878470365685021973105029656857972622533036511574625176616547061906227980110135727148235544463299565409394125076347940823254509872471489204109274310755934025420744131644526805085089058804615570029369323159971475556686389492116046214350114663034585815740706496762137387039501034295181140400215018092661961075495320496513180892767037550382637244625395001214678658812325678064323715488323360249333067326621933976790912474556721130055566980909874619461031974003019185728020454236432247766394379579439359590058129053482919002050504867472199954235596371548128333942423182298046185233215748452668368570999823348993056424595765427959048059376244358839005550709754182369674284079811000007366759692106022268938956891777207784527213763158584705661278126406846084633902132180870430653955019754305059046450616474697807369174645624330475279151206697811037179603928740808738783483422345985452522113738148731479652446794118834499195073361129067938080314354716312523115928)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [45284916424801271274224200937838723645979719054871315303572487582582962767944365826231726485858762373229596897133647395662405,312791155722740595308783642970210593872894639644450586711325171777095559890394441689452554862790922020566734399973966,281815159430835933474880638420690152016,38182514126311107825779253292262035384874833940972972010659811007946235338182915245195460077071672265574472329809,19262645972675728686697972520577285666449760092338679417933543014287581388394604602499244271616794555425654610172637990904346536990321236,95279745227659230070244002851344223176803730988985935167416195023561070950746875147918899584005216885313441924801176286560388054188959050336,18824324472458768444223765541562982,1643335836148109815933864119924546194356001411655871167,38182514079275921060233243206884059093951589299844693304540320605165280175418991416029321697023073952356364298970,241813649028811033887910628,69453588510943374834484751821538826035364853956951032152626424915444919281322285608862987812077677334,5659071313056818699323128243566010293934615938022514852512622314310901650854859537148564379518184370275306512413741919002,315254232085246308890183251110514838104514507486804234508057901471312188249773634034362491419257974718689606713322277,20528096407648150403302350850894631,315254232121984847911298947357585089482091280466440953209247990896269226747186034135713420767898363110050632223009577,287035627364585074915766453177707200374742664200869695376105890762461500599751363051875865514485423242402371120963834835317664571,241813649028811033887910719,9101175952356189876530555832862723225527909393315452143003150203302374121819084964653635306032475774428228420,4697654129344748103903118615775144285549301624552268656214048502018299531638197214937101353914420574543784775,1292694288860454296077207439167078166504467233954798442888060610165366758556525302375088744560141969460818730461274454482564987810581572040633162,7798468738473829257928646917478589751704986428185560746078927653728483794233127284372839865248067607691635533,38182514079275920826532244833569095830131966685079072457274180486241546159781624868464106610878807184068977994587,3763604910482614933174003084124,42090544034732784305106650597812284675208838649578493808331666884118367994817070432924756495629507697638362950493,134470283181828375653503998912675338342739418327903,38483182627597918234027904961430479915031860480006177077403089594915372265358297313774176589371934009829967899489,315254232121984847911298947357585271644351585822660259830141956908350000440880975784070374429398901607509060472646501,315254232085264228215219175020301953722261219087410914866044926365970166468143678576591846350694581722042182458780531,5457581766946662524946834643062940347342227845750084526835941206549344939357345893783561497256092591049537641819815390076,28272680760550260237964662098270874479873355747790918849303872844840840072,74707103424299608096611068552089697154789326616481274483033566091530684585359860393412402955915798952890872212364,173312846941661027940870540987708816138445841222522693443353956035141335716348762879325058797978266031294717336669102661494221727,20991059129800220317851717004925447530455620564299611496012416842898120664154257746427560220519988766130166066566566831565784,38483182627593543565696194162545968097310418210215251801236016615448967962453548381600608280321917047506928249818,6394115464437632309128714572999529609426273093045234834288240552202649780194866094721539744633062339485470271820031969018666687823254997987311594495]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 71156169640932729924769560477429899022788165085570913884282158122025026363561726057834531522260634486078626841739223938551937064396894330069437410803442521274971342336096992793642308409193614836586610695117838137423085817304035353222058084442686049340172964673555933500461787827886271354914563016580528622524574974359522657813534729986837991232656919249204365144923504020991423245472375070692332009183736016228147111726792305018093754826190815110384503888165913164881429509065205324640683433861178359820042868680120291523526600836255537072347649491950037242126036499784826158043065570062540182450822447762762460833744398485425646280149629703494091694164630045687549107573456725667573899138000412984925286558926250233712610791589958076820468873288020230227888718919524848986109280410234741305890234620002629065027081313523259596796894489888811886218036480110838528761199120941591348482160372747281435410513990534365192195986416329321845292385115223764392107786881389784946474971432964634912594880415423478741877724572499762174031083936942701277578086526940921452898780777190851450252557350944163632091875250697422417865837386593343667266075966359356711976969594043868879483011107731451988798681358482202022148174005084191409511418760868509465978861420961743050932896882659815183675036904044097938296721715148420570336732473161834590420975873347718953310538535875322605253695895581341723956810036451479825875908494375860412745480777092232556484751427906253362277612304411507727828813480631344928327050925889280072591478783316080142641254125448051262312187412963372026516578901905351558519935388006410136986581894431763792547907781429007470642293376932801317262376229151997126092250612995709754477779415298528277103964434021319270223538390009242377400161648312462751729946503463490623257433749213994567642788335530578491429497595549872646689501722361688181913597069677701504451654032009398322033488185929101202429195444444061149985553375820440521828301576139839608757967301439456240425558578713416223231448784858606894719860443852147231480259178968208781104990164996894447408757973092069924753695559739158872391460024632942130703290636973647118979284393578360309785386149405398028945466153008023577024945272244417009693159640702295608596187819916915529661912967822093506707882891304640414295617768560635556417571101379547512812341727879664881917053416665875428774477173077696994790315423346339308147003287018927472970736546835703358584723360155409221453669607536248311814536436433568758352395080259946506866530090773660062183963004647360742476011870564135890209612206995445724558120944301577698691549125757010024598480011519542839859928768574557506134094248859893700769618061718651498554380939471336810580382283894631630289082914336990894285876952589876122117439582639416518060728719185942141699205744442301111712095437123484039192425458985157290899988388235089805066199701530468848109530571324297026631853)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [157799504936680306600595418205106506607789800786296097932818741472944797931734495407128717865496151830727285190501161282337958643815887776850,72151925796941501508868752523511388163588249867293611873803382839542078212280232767102775884991897678928580553811,24896888243343738925234406774404711236678246982435949785715739942513227105872047901384468038095598245162981486599951021057901686394301524,169716844474421422404659792027607212275939396402811593761534955864302363551357864913943333608682047207856659718166818744502600761193793694834,4529336991694758264932616074468563554238584041995012024356648309004047024644200155131477650790278365253280191008888433841,2562385147530384231474490733512894915483679511526640805107888207531068244772751849596131263506289851482901316761760673167,2824648595313132226620047013322294720447566579155827332014725868597948837607862250955908171834211458595075197291993345455,16414829489969284058152785928357830932761718210,21156353386433230949813299554272680192923955938972046983420757846016635886502813950228608109428817290532081900508272352407011,4660951425692861371977570978788895998747228032527135803387208663537947055635731726569782508302201369233829368,4842033775645075590446744573258850208075659840276417315247306021838084192537475424473569874274944644603470705425704398330,1165267732890698115264277598762794533432831]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 8378126866084371269022139524003973811143691252108361517967912962675669772947764962455848447580865971831959160297674113607692673956298638713387377219008189843177340718980935343003425875606337139139344649130198669076217746028274356966505690549205463502797041145215978199685888092782656583000139741518153694345644054399613325248601237526675426228510512659604491743583235857077453964718194430852359845629435308974361554601017886231471185507868938922848756257059321226315200527448582880867268249218396047810702598501604361162091656117317721843383545654227672656218798779782766249895538058193690119269831861643141393734709591502467572031005635947685255373606130982561248808054074069461854708062404072683947728217416494174916838062845502346315634327492599752391448774678051157300101856563093500201799771729408892117738025364583354831996359167240536878856007182868025361399815052645612712152200167238365382673931460708906697052930172499177020823216860165995934372911560988119569202660047782219540855347078852634161436770295990524602247335552214915664922614852399887392417883540484012278677456220037827310292029525321969956464661617395673712021040564383672220587512454672216870884782445398231194201316040625442729101948962877757007292206525971221575241657589987294220401154936816432930225022227913555190035967486529093681250980566853831627475240646528422179310300658070901384811426490302181833966197715569005294879023406714914245583939866721867613413400235946304906230877288936735948796892954364429178214777602881362675716009413697182738158980644277737746200828483521028360355574705853614892368815882561535186483955334130909684492990507052359463482171347016328710486741337381191762856577825991047269240041111558336347184484325263488958824439770009470453182028291255864567324732503760902041404313573191558411488956709264200280609510797235571014954051718481982625077127886310327620953053957150252483212470445423002377352684342454241933050208070777812083078249955300432294984489852619085178150624468165473533259482883246779161671877775954634202723861639941158212528938155683535707101105129294767752018909000926530405646582438319707970469348872355346572914698968563742517612846893979411601435189569577293126837237464394536258971154888218079784314382662104735194323908316782756200057534652630567386723436067335329049259637958757296074031779841228919399614668845346968420257165635562666371312251996037174513823018732723318317678847412483701102696366933540706520941802759624126437191293392334757451221148877428235771370750750382740018406590286185746232116957522739058103725442204967907054570781522637073187948757851739296958210195579461561794906641805322616089396763347111095879551539130135775374917159121653286153642273139662688349812533792843893397408423991866276489802329099116115562291275779436559802503107239605036950900)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3733735970368301969457898139138,2482848375502759127606629823306348332592648,252571250107121857723318209270058233353,38944762012251705233330202360163850,20991079307324487430693401695029667692201152584546340601199799222420366178399056261253538183473736125800887959108354507386411,7798464258163324787605920848670023347171383231631509091018208805593588378124069328989052738276440569796472374,38182532481019269972884758810501524643275693147857821848612752507608397218144653236522653270114369304540991303314,81921826238576995850267063714198750394191792372022423518972415841997614037052020840118298207282103909626872442515,344805736732530969027433681697278236059310806217346985074543214264248491613130690823609297923760018236336715067403979,2582562669242246017999330391195887230107885812333611795128472919593255632921671703075866014982629208907389804806945222382,20446768675853091380364702764543842,30506011848043777617684252483956579,167499928754901619341197543169636216679,343917347135105603694680403496558138669015492862125147990299177319681289161736612656151683521253205887572514208278409801317330827,2582562669242246017999056984855289353617339254078681969954900272812015580576655092211427141262601040822856968309691232184,4660951425692861469770219239868158644531844962393151467695670800630302614268072030942828528664650622104088505,8807608129509460633406829777668591195932834726790822755778277482307209577556970540599495029276248663126028219,39665940690084158183132917538951117680053091195207380637868470254762087089389966682390485702648637087755681428332948989521912,6261312288223456320809682783832597191666697228139122708263011826152074325761462418534601818153984296167655728614146665837565132215830561562836663725717186523135]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1964068268828695660561114856602401322517214649736308457399972432147041113253672949579686971437522789333664286185092897355300270516335682562381031922868317262359312641485146647483655546291981970617642594461077145398826202544283180547756896632398551644208946178430231119650735062519363565149066304643399898523339986927750906432228122987414438742769194094913727346178959793432657832830118595736624198522806413337552690570355062632087652775220783626985720978060131920428786755811205643506798580289376246619505214409760268562769448219365616524643543559953265882341628473599556587852460510163812030344194725940546449706334521992051151287149211144428544048832051099500411598537448042807222245069323254389696206671558594216390172568810673056522626320238277334048097895104382330051478355512214496029341939028373443036398063146525066243838604634371041268921464654380747547703971233650225250943934990525264879765679494609591563832964795689255895710257537582213814528647457975715386800007434039856500716434503528645345677976267283505119456722241706069203052812924398164580426093930488906216372624429683827805695996330246328539365458299395729677434423422487436099404151023088367930351681150517885198377743926571513037128980733312981638687982127814510773841939750327049692174221274055891820445660417594072128313918627547768381991291913338328449838550061982688671101122927688913289379861026806840409473443755373900215005634193251852624899195603405892814507997583880698209048439975166464566458527903760323593754583612419310686398866505546836195072236323623871051731295941840453292209177172825000288509109948072818418286680652200774416483635049569092999356125882742436170400696255127614917628545049773246719216069873987213786434296708796339159682000136741930562947700940006654928167780048586325279714256899637354799167945316633495185592758506842266001914647810724551245542944642777823179153083007763717919959907464937039835702766600334120377314222036632684424726472129680278077092957105416331387972149280884183783954487603688878095048317496076845732944660564702714711667875783866481706834927054485180788083500104027671371520266683552769534366123050156341723835795773235180243697785610547335758247465664758823706856032684972674665477452330783457724813821240597046833115812828171741213433255634091132819949192891831606680670829491264669724768938142936561758366510736507738429041029773407248036689808727136710999080700277487324978662588596450328628174044664643829146986744587195469841861590383270608509893887618491794614710053600230195309152583947439285865906899814169983672617162956838420345846966350879255010822932325460954803026972393287582440500472725469208504712680906042947128527507363092242872296564509361459424080934086363716625419791319367916470908479428208249488138577738078208843203097430096674828990351350289668257131418890009895678926462422365730011840779651824)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [10986197222862293321027284874193653306368366917101888483435,103942640258393862428862139476029879640676496274759734833742257488476937182672066062998085569760168362415220848534702436692179895777345354335053974450298,1292693544441201888196481783529030278557085616256345216170260852649668136061917465803975091161166062262644690368863159252666183165721566104367250,45948514295815562727652747820488204783630813258008443587981843667436611475335298223032400847513929763468252403435728284004541,312791155722740595308316318398735794081899450445289837629885734735944319210093202664586063823049036834500367643423014,324943386133169425940555753177174664397684814972200495407204336898587408471257947539283155157210979979810740455022215192822002007,38944762012252443265240331392659809,30506001942105612037758934926012770,67492380610017845541107868600570903947070802200939130363035155405416429319429223216445309493646556116747737477480,38944454997077333360948881503826286,4842280038183766317408815374757384174480130737061377161913601276846839586037437112148859155835327814574948640154389164402,2562255494476982834191460928966683711284558458642250819753015862196675301715447803294333355671762091283170337035262612101630271795572,134470283181828375572433781619954354900143692099961,591098637473604285425969781575833407725856110880318598879719262347024247524976268962312291912838119597605650348224892,17363782899462600060539655248458178,16714488300617575247801397398778308,5138005863614841834119464184303257406641703936716124192988012700407489390409931830115759274933185310930088393,568963797081648116696480832371690743488971355896667095555649407687621547167380446721151695177070202171858,254547866806943696446815586572105852627913692399614386024980308985861922020408865261164615835285695616819322386278897371733668313,9101175952356189843933504302383244196067922440540428978893946093676016427107545594437897700410349747794194906,315254232121984847911298947357584361018308355012158266332373133383862511812675170093669787642331836496125370531164635,4697654129344914986046897244436526075370788561427256744519714878190529653527006688025754314965217914608792029,81320599337386894543858096463578834768676985305968407849092202130928782473743988125735857380165605947697367462366,76510784127866084093140440201354272536611587445804168753883670221230818390309270033522201831473599643887964631519,4697654129344914986046898337313767887506765963802413403569312008426148214608622248356539023068676068158321121,38483182627593543565696182226666877456666898414108829908359384272836198387775876243769374345686662104241089393122,21156353388898712164868607212638624047274272018683757458163834958588590064069424667331534749778373030388956286413532609753578,38483182627593543565696197146485386556030271142508740682161057218185872779206960248794562131762861436156929749484,84176463820743527802545031488056436190624665787845080665222520086738477688833439234856351654745114851566686417389,21156353388898712256613034075989494883510713486355682020663322245282144208619670004822007942230575434566098809350952593764851,95279745238762770764836205844341190039490794290546560970020083962895085216332238323980083763071728947438071318647039062487335661720096059894,8825956118437381225871071483008714303809616989032610614819063108218470844577836099876147215724538086383792633,312791155575956683885418944000482899450868248864114856192197381615501026942194329733566684060705462056102946800775674,9339699808419157244471895363556381778548047546606305586536283008241141568821656696883831371621206240172028412,1712162326142904540273003881127887267846209802681386758265101585854975]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 8290012047102794271999403417908006741509022555599364520465424120337748017589621369275336416544808899806620828187956144310794985638379828767683342216978403981445081480962038099349852577431964203263737635659608140508138691575907922381978940968052591581936299971859724261085013943172618475889713786165389922834506897209146919157409108519736899228532593038644184097755164841967403057249796090950337631908856523649319541405178081524963042999742693599608779758219279346908460967362796434398418818203147102891417857060753294212408776766809783415014637946158677719357360946288388228100701482318093493645689139231949230691650174590175230110734910811615655159036979305298679796545193335757369918287093785025775050940127438836851432801876741188404030222048227663309351470968165241669510808971130131360197652631723696706735201330306904567983312547256740743419727937535516726322157761735611644432142247181721826772916046737699332319893568441287049897530092653383831332467647522719693405502808259064565437809259849334887674600356667567590701149817718816811572697448472520601094083818369066599063164104361669319075518162237955524895033456870337143795883366906474425808176511436940774264954723118132859863345601147600790353916422296990760281044194020133801422453326375168795212531963982899814766851840133612451164142821446348318646463825416746874400758822300791462875069147880923254623465742166488279380726847768422364003020108463868052545594621482070622709563196575827543550197411988150154384668206405229853269262719490232560515064650044202855658660304930354271379810903441357952056507800297001058985125502025715902027750472982974456864491346107634107362549847028910266403057923562781167337363387957926235296630627438979393386309781174802195653121429321994924305996912085230305309187760823899069414566710906412607931568858124006812531409491769158799741758413262899994940249431270378410504506003479250629366670678618697428624035062382611082381244108819378908714356910456170153034749753138389964438175000215871652625574934723377531167260060867545017143480737623810855303304423997443905712260654502045091885465624479122631442178773012730565780422936109665937156398072732900468407610843250112280872508764511565892594109672158032719609939726016094801865168539921106343394202792798420571866502234751491858791879675685708081961707128404946648402051534099201483980220504994230222599239794478409407364249439580588466603266589665673674366130632852160298880661650126084634572998700340271404514143858828090360878047221076911951508873857279966001953271812505371826788426822304377667923435006661336550704656678400923409332934152374844805729109034051835879894321502916300888837181732735488225272154494922768641224671321166904278655504523926351159838221790794710203369635588986706047690808988463056687849108713894584591367919947554618748898626393020983537539155998779895463169063634326890791351736410974383414859201)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [20122190605559227364356644617630212,16714508107658203813890193831277062,38483182627593543565696187697343879948696647813773011675479014197466802367483489606899740273593359493857793913352,70498515115966438128285597140394369441923511569886679871067275947417672127889723252403629597222747696644231377421,315254232085266467959961352824512207622530091580513695705947750732987981857729887489433160633387043949060847766188558,30506001937268728167673103746118159,42090544034732784305106650597812284675208838649578489388908733244570406866751236548273595282217055590100024537618,315254232085235109619492806906029271914797985138988720362380681290639351377546134439358981113725227042902873087259156,69453588510943374834484751821538853001893539336875650988261388665304994938397651611969788369082364438,72151925796941501508868749539025482895002980778509696665619898722326081305289492158466776762248616419703822332439,38483182629838483195227502801459561883935473866139830013174327078730500511986846587128338328208856840634756084249,72151925796941501508868752523450627879517837636006099492187325738864164772881020913688748724282084749501089821210,1365860270508474260459519032013963805522554093118945663600851966639722879703911509804029049990347587057353854174229113321652793518705038629909077,20991059110099217219643278675075075130455238203395113995900025742117743829412747720977991400843379970431118953169996677755544,18824324433768419273541641257104055,774433390480219259203859593549929245009952149003633556953003410176011073699070737841982595537172383999751842685325273130454864221196306134184655,2562386379444304769989059152753478122759612580934180513653532977415668788242821326986768482558904424208660171802147926787,20991079307321330952694495772689380138411288960095259565706294615354840540532595083124522317642011649364481433845956838798084,1125538956478671863371899042985946216059091467328861027,3792992299595484419401909501355675206262616665720854380066199661787416319811224188657890995774357620378249017062844380052,37021696637398445754307678493556217942530116750656912003633722121642399684024944708524403272603259443651773015497558062117790,1419778842146087140891611471760109710477379162855666526362685441648365602010356213673018183234593778423028373129174038910373900432315,171958756229932787463207633054142441555248572127092680107982886358865074326473799913560870776005718498064381576518530469820740585,464428274760167794114423254924427443435847771020900436242506647607333439219360598299591222626273866391674209136951766131244214720554710467676061475210777231966110594047]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1622249349432202516606319327643101240307043974390977113193546817009119140770349584468132473828133113343764495567363598965773762972797272005742529065587188087052100850529331352575707174009673238204259922263791736569710470728509082074870461941916799895845109445621664351456707615229383982124366374320893462148116256222069937047559184450817662664967696606497015036659895354983060096742542904435054315998739184971105379576581371860446923096402736343981201090955844850395835089968311533114892325292100781683514778804018422389733912518349781007154284519543139411559625149914107050808092136703791054489482504845083001837758705858787772526860646828219439910521179670062041548929989546483084536177766390668931013791257083129493303523923072200112508548121486365259795376415608830237337507255138850168465121026965372235443644002488442299137521337016770599815469427262778564335971500821110253498537697569855027991176152134020098032801548893674245123622905044775823049315799741125873649232207177291330279792983781578836920393868331767133984587156970404384717973939807690798194156919491433796642554971545612087297931721762670234063420586578879164935140931167690289836961711750802193274397129408429996757016906474613711342134537979664921781932316766893079282223585817090863481388023973560248900724994309351642190816925073314287067267758204651368103249319320513874221411830370708875434609932984498386875264080344108702000920104812482484193157779936596192408956004762718460506521095435222179441237993403015146768514877842874778009406106254438224792854272836838943184059473158435297897132894738057769468300822683711014933371430545207769838866225094368884240831972923652405821760280267619072597505950286331689306292666127873321772553612615061948916218990445431571828144944693165881699042428660048563972474721504089597686674347859448134700488176949582689087427643133529422980974832165874206209167282429565073165149255905467764937855588581995986326487097106965756332170760131438676780289845474789522918681936070512835888339197878985445556320675077167877751710612304721710576822356395952560406787749777004681376495207415513309351520990275035951847137548456030803155989125354598444758593436188535380369138489062612629868908871999814696976821074152450395793695333473277923442701066140473712953401760311734837620309988171833557353689870980363143200816845383722061306716315464208246442829099959894349657319798452862242082690639040125587321143980120808319488874129718724076221967399333782851049538362801231170087544577366502506565407501031573193040311232147537252780986117695411330118545473033533914319661625530073880134467523474786640434334156359992009649286958891073309123820188754407960699160512813969529398021289429004412161057130377776204613024824803861243856439505672766368276254363103002165767259903528827395501984460624340360660967472815202597649673513389)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [37021696637399197324659262845296482444258604114615533133973411747595973306205195267273712396282310959277789954436302825960459,2308629783948037367038113050142697527194692,303281738873771447348912140033033209734615881121682565862176356826941454050367944443002589797409982601127327938883004883336803420,166730899191918110533396933455264201268785383933902061039306881958531715946874984840368342319408350988417871933439952294673971875398245528686,6394115464810636884681218192342818131747040706885558339214972258588346797120789539520974011700449907681637037092612531641397573972884634001089868926,3061330624213527455532315027827223861889989381065657235706516963972625646092250512439362892795307291133238453312374779246449315132546,69453588510943374530801926088682907204552838205101696049097337852059363671374861934276691046900544656,2484484004688651530657553547403434436843298288713004204293118062556907370736868635121929204321654814834901748594647887598177598158010,10589745516807471870497435597186427702630472697816158202106148434358605269236832501374502760321098564572413751439314411659732182505867401859516445920,10589751614344841593464483341656704340004613928546636831468832897627667741028264215763225134451951601572570472545442970906159638807719471468098204905,21156353386433230949813298733653063039898215152073686333426581462876905855640058696397245972630694690158153439115979889161477,11630828274860745858184081326947175899125650150515856462615582990867674174752087205622667464176018032004755326851948114654133293351548184,173312846941661027940870543227453558271430784148585692242440767730984304125105388870479037537990159569115714112698369310980158787,20991059103942352917830178839050062877651901262610561584664443109168036090762755675048162549397978235311064552878484484109662,312791155429172772462021069877268452712809608936910484803953303668841086987387482537835207169704948789451330211132817,1366728194258278254435934752907386102756755,5239115798283600255754321835417,551666269263601984892265801663468831907138087078558715647777455714719272013441315015108505764617608936984579798054299,37021696637399197324659264486001569226296828014637564866291510745622121381996510789135536619493412461034693956356492935411101,46279042280210687027148862356864983234973761712666739281503424000305424716852058912842509377738359297623578972484949424321984,281815159173334733749390673818695251394,37021696637399197324659265853033272215678916482209157681934510376995642822072359081154380452144116735560761271398051874977242,4519250077807519204670320171544980766757146392785771076664524381518994877600304810738122052508130392735185283331970414053,551666269263601984892899967634025483467133592823995807290323905820290284775985440188610841455971849899282570468767210,6590990162869880852989011082525877941113885076731397879191518846309007656407496100025857294857520822091325883949055176551423494248219659597484269640857912718847]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 633063517598011406769448585429667685093699084040787729357961980116600486637709988042817199342558105544604140373606623828555999638716173013575136786570841148936798791847085127712200049675404885097078659036861495426787129491944916186288012437669747434013258441731216852437753373514269770870767459487085765696061355510927645920755664632492798643669721999197973334966397538016338181448007499451157571177432488942354233846170569742515557666150158149349981428427665502258021426948697196928900928068850154279646465150542533440481237756047224781857638981380806656403557976838331303687540960983149268204769088168742578880042797117996396507560411757528388597007870611270396179222874788729609303037631327836094316904210088382707437112147701342019948395559511070671146503078473465955572916334933674792780956976429425499047934379106240977370821929373071543440335597077848205812352953904161341811908649817975600722941926254512448661282535139759338413197112845074944789390668416114409648530267929772175263867818084606528555119281359217197473957624618973616233323124873152621494410468180423857164251188839714283682159625778605534254777567106740602104812990463928927685428674546583067582732518170745974561942865273712843388251745207881852274335550915555023425169765523970859134175750725763199685401640137242724031524685357011405971385827869436123098121287158069775367585107791610917035432090028059784161762414500638233063307467975974708278004193539604044713956817414868707187893878573701094285577633946397514626025978441615012909653728475496968305110108688639964435366616726139167172885893165614655462179127370675637181106143358993802088439604970247267637195410477148069077707315499046555773669103637030200410232836925620463061100626443283210480037464555018649043986500489469514506872901598584152911651610708526132483465911651990569399924614352735161070779961738991011844358262089383338989101215827785453361651272266214177737510783416659916477811205727372217296102917710319531085060401303215660152467807687971944747648448937363378491216296512150195231996375225646151164636437157207751897536173181741000888350049320700113255555929582596922736288204896355446801285595767565439521899710655427437471750949160579711044280750522424131595411753278018729052695595040971091735237419222521973025200973440849418763417463961030539444939724171446971342557624946631680476697143544379380942869666529073024849369421800167169511507657982060746386260639386900313652131090860170504974181010223144430262651107547164527903113757120363937750185353316741563661099488026165708713886293283804577253532231760506178180455190015570630655645155050731430294743024816155709089988273209836451765968972628880557374963688866773329380097793350111500781095952732893067133385371856084106349632915365828377292778029803824122631707029815618035344204014133186380)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2582562669242337762428381193072889142782418602437608283607720064741321679711843145414181263332447633275174761592325781001,7798468738473829188669423721994902412910009474660075124720661877547512087325337064845996392647022993001788940,67342073884717039171419165242122660144914317270331874468722833946627421484502251103659469229802398150338518562324,167499928210140301176461889275188524582,551666269263613184163857410217502686632148480608857468521743923457821879380259828566629690668877426700250420730771183,6917760789623137327144381442555251850386881220009859319966523285695980363552157164953874359850231438346663765,551666269263601984892899967634025483467133592823995828682686718130740575234416865178196651682507348895182354265520023,2484484004688490133883308813805721123951804653389950049988020541389627742812853167952033928002632363593974528798407351206497952577533,3733876215947691549910045865983]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 175680236077733634068995020075824491444525732207134831160577193806138683983378904138249322515211394359106018267768152234397688861789190740754543506225452557388285646744167180012518926914323087757948487797171258390019015489494232691449804799102085892164126421433673314290965750875595428380432917021401317145869169317870661117785977035186073080716331410339148960605598010853393533194915627901163810701645111752802375484951555269757754068507023890813803091782123030275224467986764450644798963764904760250691068757870534598914023557304466082832222310894764836803357212853253565631525697444416725974853972585960213050309347639738901686129628723517895751923583117334607070092328641161412547600334668283791145163880583452422313503792790976064918008948535095690500990488963161520974725653281772825177011771802206010797807871776442591719681862571805545129524985604142750339841221571343362716930712954244507332708002622882021421996581432796134835342105627459771399474465604770795910360471156174950692736747083117029583977904038457373437482099197768031789142690033083131776439145907917625670049220579344867653419169233493087507280543876449831745547722153340114593461340598483871508297081027152210182001807341675171796772814879207448669922717199165554988812169138883785620022620753978851345916374123468530142193545344189305805386510626287456588706911542220666607000807339847928113910667840713026221922671217931507643918455661533276625372627747143616712381985138042225495671780157706993520820891800774598346958605020296363107958640812205726238194979388742856554632683305046476321290055380918480732797917460577269099362401411846048717630363446293378385186289644064409374583801651133476844879794848076471576548687761960212660551659628306955691390488383347243983814047215496924609246867668543741897019818279542001028523644055513256595405271015537052908139670450908433587366286089534262318747789481922147713998051867156475945972788569867028727264204515759959401398521134883069660893336969774195863157459319890200987666003315802001516153866945742813041167311953245807247570841754810908703555221074203878245056622612232180731521102410335387230245236569995202155926533229833569687877666438995513734509473470588594045239017829552729448823026567631233887689997856073300678846447819230873393473707923094366597383944722141845748553877500765087247555884143182149114470671022204456056020595838504484015530041617649715552595808335029160588474215275752347163544242729284976553543970509569548638005301142308628039779098473293267721451756729994527740855299405596594564222940029860779778754160956891142670685660663008868223623464172763774768840701280957908641128357327749875128214000346271486789187882087244750304247780976160587657947719918868202672015236827130431915233138709332451436531929324073523111891987926168545067146314005381463265631732581272643621590217052029239509427912)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [5909976343366920784433604639620148770082661948947191085187,573444107586028821276750358528553985838615933046533366956096607777440740438080453236740817505655978047639,44708187053592298687563474558115040920938071298454976441948991193310267976013828709720217897978473653001973923637291770820847,568963797081648116696480832371691406097073734439347632249415120060784552689908655609948160646304732657916,315254232085282144806058108197114522161581005532780299604786648744957981445251224751176646671180501228440984710396158,16771282080950752224850622560571654504224176384,315254232085264226848120685763430062623336457978555326440808771548678781175631591239717235119045961846121027757783298,21156353386434583710340972907042901227345201596990504413761045311473962786194839286154441882123171522707920482734119114094851,69975717734966130547201284281163740340609220150973544135331905108374943566075575599204924289167006714538840985358724382231115391191435480130618621278468,244591987909763624186083913830461126924,315254232121984841896125773573303713706650975421221117221881944331977458494397351218284301564869085873536387220879642,37930559479656249833756,38182514079275921026813627497877773615649499290329079458610784658866816879277502875624807236057889420204885260579,591068275459996464105212415129652084849811738556272029098683011848344693032525513497599648365938300139145840644176167,37930559479656249571625,37970849813664483375029323817433387,2661936219202923920066354313941171543118966261164258077238947454706741640208048652281227092005591905473205471217505698500284801726876,4753999269073784573876480522653,312791155337428344777616693225543862402096313451894883581348279735236056851262478500984050588637275010413647221602782,551666269263601984892899967634025483467132688198298640757547159198911225584263200911022367345357252821244969144662495,4519250077807427460239629065111360616732875513239894771827543239875271643269713408189542863066686624735024093331271563762,166730990052304665363870285963212371053073136054750411492326589756297124447655962068919284200691730594875667119473322860700431752912680630783]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1098368406662530938999349470405818647905731242663158840650819605307056695319769022565963287098281105360088064640671840840987705839434353983930905041048724696041295314383990877834558910472060688541034813636681336659364059822300449729536485832380454934474145384702900091130293940524547331911096506709988419731170295932458943566151439340780280492458031411828112517759978438782627897788690371885924691805097965742182971484946885806703503946794257048539868044125258082531708946388995415707921027859024227686280860040217761477015592172024141460183932042696612886587978278945256769571045696530802531784343680272204883419427882595720574720474140706033758139422418828104998051423073859058905593679380429050369121753703207659447501458898943242314153248733665346691590568955183637734981323672709415007476419712004179249791211376242295753186646370986476645752752500695034111159187142486023817768653284361643325366572985656560062945600769994369489195141331250135623001179940584114949189700233387966535047586857481325319918189800576430819725241943674330180173925251209380542192984206611688456171409052703527763061066832862233507211071726991275702861169481356345493706127399920284163506856519755738655921870639852189888820644619244795509783857575832208677234691529446452755524549444076457262519075661984131182621559938311896821476044357248150041184525251838495054280933378631538243182158120838790165228737067584521461638795447177146116718279174796957389773853322114148135860923578239734272728298807789068659076430693220450111825431305065354623720885903287958770617086940827412273529127305760283090722474717954275409603800611455905701018743458936816014835954153867420835085387928548545450903360318192754254585105113788041214669109757044224043447956612766029049102980442928991145929669332498506561272726583526922428726899332925113028819938890473482616670508393779520119789475227178851024392601922158119764036912454635803511637567880435455270999335207613968813815981003257736011205390956611965887975801255293605085896149517709387269731526260003296622780745996245225245950528814616526544538212288674390423076983021037294680516578343117556940502971069337340417838923270332194700457604094846835400312102786031142798386639216129785084629939319733611097418102021135032950128150225393319552280189175923352153340933461063771983310912147161906164029990599737939933599044752766204457070636736830081791914468193687098682186869365130366647896997339476506488447595250186712431512829209924139714420346905787501881633620254608035560668977359704798261094663815904130668727012896677844133943352964998796581916216715541962865404431740795651397992553400137114823703550195056750699335304291752885913325195867586979795714286218138667245049640111360918205382380908558349422254816457218692652069340156749616592373760000053122113302764428751835711522184660100010121567324871082676641655172947958)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [4660951425692861404575617702153871296202708263599449851463855568959592501153662552619541071637017532563569178,170161630466852544761167226254355085852,4842031312719038115464466286030210664689508873622087112081356502903042604693793286677309330318960858269938360544659618434,72151889094243864628509955381298394622375891509582506739750501189892486306940592407825216492851005934547490683575,69453588510943373620175882857872405211056073717854870062945484336867864644453202347897388611336780579,561516770812714043711669437691751251647533586515227600678037851538643285161684634882530065389834669421603663340747557,2595534300019553045584370958619241743154505442413038474329411866913750402915578283762636097157158313880266094896446115372957991811880,4660955911744899055984687064963273656075964705164126425391116789468568815525027809316653262404942952357018426,30506001937269171051664865461287740,2040322258395047904793531562814,305886569966500165568838463,563979396199975259647104400449994398884182559670142185352188524683192425607748902442972337480228803277617299141540675,30506011848043778176200983613029190,2693952183352340894953517923143,69453588510943374530898273249001529268700631067623733841753781414790665761915018368836056231150992201,568963797081648111225803815058273571712834159912461384518966598489355896602247980222359961732373710748490,568963797782527026916278356215074863580841221711590606049770604595975525414896512237519402420594779732811,171958756270289061298224903869655489401354756012643312569938829461639373884900721008332884195659256414538485482520746091174017869,16714607142861346644334175993772879,38182514079275921126938014335629165997206645790092239738877438312655718233432243098590418385890559287270771374930,72151889098723900925546761046939122718255107703050248174922399103341996847520275439553434942441672524596447918931,72153999119690356533515247212720161393036188642767372581934028217106364999998664311833408814377905621524369488725,3308045405387804292319843400534,312791155429172772462021069877765897432725022474039126604151631220840017784226113806495922928189827406675597030701914,39665920512559440150124304173617309292603169247826589202801925676855718979176274248928786142780765486564013126751061194947427,312791155557608694957631968889988739658872317908751268580831946793787959603368410043376484235277354636319077087427428,20446709237798127387787334641040233,167498306142263419484267940755495369579,568963797281905065373468582008364127428525116299858182901550403324618066612486211502589301261741762657163,2307033144264768069783876454575798831000148677669746843542518376189753022460618575135967167801107037922424145935047783397156936858512,2307033144264818504351807839509190548171476861495417345608784571961487996276176009659834684230689648183230398627068015880984529582993,568963797081648120675066723649984543340131719613914353053064906275275007622027196930141206760695766563736,6590926510152864965689669204717122897090905034345414080209606994158435985473921066176499145690630669990610449696531060846905831322888624022847767900507466742726,11988923048073344115744424286369922617199985403193351861047828125151519229542092263548602803353710241634372591976882557851924939033966937220084513791]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 6409092794738994529109171557238175820377637872584134008477636303068453675788903601027532729548009644248106591805570898211814686856392987372141431622801628328621476674930236691762975926850245903626741571809385493542497297835965248812294530202452366116539810419999603642222746852141248428569124417754960260715691452481089394253387082074743428470859581961712346654366788729855555480148082107576481948996009656750289517429756834580753494344329477147574121323624107207840528029575627003250550747630887304457497782235572370552884267080562327680300760040062008664766924332396535522817358302732626649817571434653277424502992567824622109611004056773947879883485629928009112293867148169131912573438336783534362891010374630305117121397632005304881750170052651438953447360082362542060954872228681341888346120757555390205903831679348113693434830327071114626742027894348952774312726861384696287954472919503420650424180645332113361716499010459573587970644303839302829299787419368699988516938705141213076446374447444820683879769943963914043858107881125412612940563720252344440961635318135803677242326683322505161508793164408101914248145407413495110337575151128412777853961870901541944437352883357802274940425472197251789904930774192412556477750641217258914742247329184326754946350142865435593188960461073576673663298024141489622267349899775870161933748842754256974401472662232703509534836355384191036184767602918235932483893755672733569559712148887794948675688147037431680188552082436335071719744638374137515350809242656704517887673356446718734611998732630276248979805053862181488763745421215187834995801490038005149137537862956113592331697134135133362648066700567763793141791037194973287007965601683441035406346047260454647102989804520249611538684636413172600867620841283745933622581231416064138302318827516311616033245039422174373977869252722652498976880960549957962971643164327381975868867214101462244930747117586193562533012270471368079837236848511057506449238180061536675237188587306731827909184434210156511857440392610251319266738883016248144470815466773897586458883005422694577577518486564655903023391256290124178975926984177140241133511794623755102836184004549930414030314701868314116727301804218836427354746232171369713347764133949865377131809747165441575014871793535842401368266839901420654973392834293242996059311616645261171026212485532528965756506913421750404890423424548498748535483573938734564756045080001032778993540001007068883188716198141726870979968942891560134882994683305242161241106686927750939978426546156886925822333884438258508375340626494585429465495980146175292254162631663603663233266598319590205349883174925192832745500305003386770906220372343959054365308415023468350066764644948086059210677123096978516461806801052056731740852744323797379783446287570536346977007852997201240816500815131139359579840798490691612264919637109996733122492161447373507361062084313657802723911886970189704750689648500081943950309052121284)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [561516770812711803966927251736412424378852184216025039675626192207291922282319844266494932268862862727647600316627985,2482854357758896994684024340313947104099602,909405818912699452859273882662080868048143480050620591967455439930137149812371060800823079804474960756055,11689247316071213656010026935391248568167568044332958440801349141935491907855960426495325117430484719359445278406945019355931814756648893251099671899,1075146929833856964441678152608297053722803202448068933917544128088417445146335540541464035722293097381215,34401432907372293261343948778257771,38483182632078227770523155274455905378522538556817972598711012476006230140867989752866386823046635479610362543471,1408687486448312017760294318597081705132719909627789476515383606027991705425169705884270581464265630605293105667729731650137882738034,700482399175885653210298252422379993181732085902196084,20991059103942353082982240173857524328607644999134977319531748278357475884144756677260062989312543763179198553392190828166534,4697654129618955447796063908667918797123275595353584035997125214642246319516454195679065284203457229032111496,568963797081648120675066723649984543340131717002541942438124231871584143914460735834966869793788114615715,72151925796941501508868743569628735805020262607693120070411335665536802142645541575798779534780279185058232909311]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 29322426145559243628857210866442445448716335024039491804166821072843750827804157697109548143027970597669297833137408861788685433840359188405925182281017192325819259285138461413090719744753441767222638916417701682567731565435202209313150922600866416293302692602629223583710390483954191535700385503940847588766047375468355974384782292299378662422480611272332895555243774216002969498025339303392291589686833470753478857482933550262927420754846046390247672834182395076135609840434698118102204684077384107280951667656888740663426254845151584597844731578286520585615708147072038868777635429833157106090443384917723960018076447818709959488882969865965803740069102121230653498928699794162249679524350393037715083226149623291719287837612403756339483454293390839254193812869104174274937237334986349467641460691420306997245467996872604900953475480198895394852190193562676677433197463045493510621735298996574145694626810880511691376396788845944475656704440183131816435797027333424790680157227939358492479805472546823658061604065489459983545063503385891902035755272192164077402049372795900445108294708084278506212027860367178180432524004119944355775307712986198372424554739900764918224719250939841219045736641720298120764572304711523536247276599760129937337379907685462508332226302751493901367850768167603044746180911304366465737715065371073104825864457584286504534022798085029784651144849468316449230679799942560793661163067736777032899487229187318145956238863297464811328760343050744831073239402365509245806215342956926578936310260440123581359048595828832677737701489536043224461254903263086505238676225280162659393700146780900065622307833493953117268179416046902542787608583867025523466002167203865328618067725177701100823063211892214063293944695939201866136378750945882959523552770787431757223783576562934217020385649562215353496438275872482187251606732282141873317544040196012946126371703441840162393402995011493571444816297078429786357978564186846280859926641109383326592996118047348751149151560297486709383619882045963567139558692020418076228824263409094319078743092842584242687542186741624500320646264176678605775663537172583587338457019956562213627385453844042653338241906612390915614062453217838223586370258787760451680219346671961173488086324542175032391677796034328660520590747595451441706484856888259040125496818290641683959804681338382927717806586209979699182557903124640997966813280693215179799265411239212036758643917971912895573589512518864642295351701676650379507681021487553286345331123024424627635017411605177715425357996119179794016915280722531002533298449844383976261879451721167634568835527036119289352764266513278661977125630305518230409774053569785735560183791997298175562635810442278803123760009443566056150389716736389239256044245377775807200172794920227452338497972988022289394405215004)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [171958756179495755252896290192230713139116092086114169932779508523737128364573544732575401909168017371413096600860151992480284246,8478221253777267346904676014929779519738729551472394756022069796819169754544911231201230056439766,38182550829009838398294851108214521361960515634334769774674541330922093559756711827840357654730751128866614525911,8825951638126876824795632609191212025570826422051164632540857571755842302584446814108840871006897008569073625,4660951425692861453471444813010214688351721887388769091530064273001084841482811948258082883093261062687014887,146525977127231042538583808618966706179886974877676,38483182627596004389643719826482321198639564829041361343096606902260396565887378895194182247300749590734024327167]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 295812032389363538778332302674072767947300008942525529704009036820389112483034086961887977671044396409596626633353457427864599226627919576822594123107233105383214450506863154622838655664631478583420140904801954957324137066559073395308550689706282522831918598937732979230623275998063077907785193599189244505212107176941473042349937508764736366408948330255047662883462909963070082384449394720979196737315291484439122936425290377328403672978556854204955335708128397971978655090548529417790145242864337071454313301856519469038064792381493691202275491140063032253631254606217201798571179795655117722376420940312967150224980566968281115405166185468983617842115916030219863500730930398758714552831223336222996482049126857656179517503280935815514031547949395176196124474294739887740549257195995733886125320391080588737135229138704122646596792067964626396268599707767095036946968142681615842021183239926593599009313343486292409342285621841023218626341572832565922492281493083571691141911917160222617819960772940804285233031934754467064345481805476918468031601119860668989823069223744674813165127554702856296778142661705777577026889647565775081274155534053554515464585388001320164839806123881854668978156672479756345577865811911583058227506622840693540990799364152096053479425796600744865643647036479347159827947099137032631825115588936575327899521367681188893969062724356982891564260666751165454500218694017143263461963897186194056280272929732360281574211888486120004279913251742598079730554519017007770445783806703886320174441612703238791979207124188454735788560145235862526367371878389240526084306432755149962821039681065765533528139417188949253575104355059798938411269562169662250036513181344445252493076270413420466665823673135059261686705688533197096464854416234235805629838266600984572979675097593532370278560787188088249731459394386121855709774273825308602014750347958357503302695782033533405040976411788845947665786240402539747607560911418442592379674247142936833215930920270929049757198138862226310109662161890197922237129106108878815357198647153546594747698398786503086836623281880600820949528708580761784643851721169149616126946895422942555602585431094573452114046246167838075943345520917749888932891033017570373904827294937629435003969036441793070930718639626572636917074285590590658923099169763004804092737814356669509390965269297166733668560640588553937869406870519073165270508923325494825254067140531809093907971023171114834978696927241420353018759380734290798519984075389835442247878509797236350462574371798718897674160484106836387269055449442690151369236728441842169645509898828987733822274875555437962242534583978982908318316637011607010830076969286186796725646338587550206553033053789611740041916075980781811550128147137196927809165)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [2667616942853573819788508030127871322973630256497279248939816474557710579996351334590222853031673699239041985389608074409478809829379,8478221253777267346904676014929769646108268927163206128953848286970582430067886632403440505045237,131243521708234492729778573122777433873406068688148264609980101658235069890965370720925693471547834839,1075146929833856964441678137778767558171330757611683100733778622502151426163491472810275460948007539818996,10260819580796617662883055907350430763618233267683576111825471233525498567356811149491036952172179859295992856263282505191867484185418955045763869140234105116862900995764734736119738201689022636605951]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 10404267172337660258151824165102491589872391321952025051328588081667305506764867108012120054596586509818399216349425478837402397182869817409869438159957370265006627602711405753710479823717614313416179824506613027154687688948290736436205866503001910276979070661948873255339414099724749153276553363074547716115127664701293225462594351690772699564266676007686940266476212124570621270740476156962882267807993638162695806927539396127526299390409323037167174952242493884650167247382869440442969451592781955858440065167603893643310083385814531176186054189416269650248766071549592754434726407818940432768008209884937407427433990921946656800225409215971573384458852330535956437787383812664531517655070761591491457206097650577192458552129601343990136809346180803316577199279073442845482585924611309740389713564319550921439998224317107509537630691194503921858811199348580076689746546230725842632065698744198480273575268214444916609403208509927278098917990356590010799858427746249938335316654511387966524012120362356099414476277194111641342154449429078342592732576140944234975270530845626059326019221282316098803010243655783871392908559237360357987380458527031484518162415028680872057615426741340036783739831441100382029201166203394778546057163122651724212115257200824341690594663898434144835620790149915824616850886673989783063648711089451738819634109902841256770632200016267619727579533720089368971640916016270554223095724282559593880423095302997487215003516558889835204237452794768014012253674518169099263110404565591252695224095180158463064062342536264749328287461727777175937027038447752791164172571680514906973828077135767243741065093546226041491150091545437742739482620167468805296428080511451631682118698922117096718756216129014843740534438991114441847593319643577084565104473846889976126085880139829110992039727880027189777712598267958224079000841591802285967872687396945670888177001092808176168199457802863204867317057788851287678040468283802038902782771231351605937526768884759428482857797415555813275386433797893189323278555818436820008194430775301155606953407398856266391024309851367724040808991522630550118196692323108646395694852774358337256984216741684397457002386645498905863930738392988856607251830250273511707317858199338262792089598955722253378534970341999618396479300244647584799136373110164344135868555299508816844350900030279353444991464663173485662835904699873655056760687238198753433410242090450956715033353335860608001331622020428019405022231003822174565199691516075688896992742814849939876879176751058625819252373700895498258908656999828991155063226587460987798316914971876368774976259888497025872735603393758659908279749472874720564848157929723916169702709747317206278180850881790852541207272306928715199029149557526689981017994509961770766316583977964818484004094463393180818819710822)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [126335341539640235991676947909270025105135322002086924549733222124045827360640933854036659]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 180 s25 16896 (Replay.Compact.unpack 180 16896 1054618147302345902175511822143916011461066514356561959771574565200671606574698538272766079634201161152893565179984834788312473442344728771537572698254823786217122917035362186468142587907177352366185088494846661682235871996279321258526249258211892447691437337643691062562781695798182605215426046298039099675220048668969250190184426292706038842202937315941529784179022267560743661623294938812233199234255859674609601793297383665355369270228282614359395925673141923307768597473730513555417618734563280030602573525386836406284025577115271087155365248550035990748300455785076654456800188991316593524666471677731898183541112967308291486038797432207012928656624037391446329926966431953272379617330801805936336725524049002840429911610707458285611981975725442510770585362424779007678960806754030306658200133724498669977861718184993399834178819363218941509162062818462307872528361693491292937005570781014698359393609466188285393882104073873298101179838249169697038485034652668)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634391880183488720757381371855710418002499936489439358222344 := by
  have h := step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))) 17075
  rw [show get s26 17075 = 32566525367594646634391880183488720757381371855710418002499936489439358222344 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634391880183488720757381371855710418002499936489439358222344)
    (b1 : f 1 = true)
    (b8 : f 8 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = false)
    (b36 : f 36 = false)
    (b38 : f 38 = false)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634391880183488720757381371855710418002499936489439358222344 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634391880183488720757381371855710418002499936489439358222344 : Nat).testBit z.val → z.val=3 ∨ z.val=17 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=64 ∨ z.val=72 ∨ z.val=76 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=182 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b20,b22,b32,b36,b38,b49,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have b8 : total t p u 8 = true := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j10.mpr trivial)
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
  have b32 : total t p u 32 = false := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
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
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b8 b9 b13 b20 b22 b32 b36 b38 b49 b61 b63 b65 b76 b77 b84 b86 b91 b112 b113 b125 b127

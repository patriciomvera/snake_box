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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72022507970563) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4342019) (leaf 4366867))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 11545476112387))) (.fork (leaf 37933755179011) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4227333) (leaf 4243717))) (.fork (leaf 4309253) (.fork (leaf 4342021) (leaf 8246941245443))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12644987756547) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 13745036271623) (leaf 13745036271621))) (.fork (leaf 653673446877058986332691415044) (.fork (leaf 18143619719177) (leaf 4227337))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (leaf 43431850270727) (.fork (leaf 43432789811215) (leaf 43433863553039))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 26940249612303)))) (.fork (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 29139004497941)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31339638366229) (.fork (leaf 4374805) (leaf 30238650343447))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 31339772583959) (.fork (leaf 18143619768341) (leaf 13745439023113))) (.fork (leaf 48930482233367) (.fork (leaf 31337759301641) (leaf 48930482233365))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48929945329673) (.fork (leaf 48932092846089) (leaf 693292364427837485998026162184))) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))) (.fork (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 66526426636313))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 28, 44, 60] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342041) (leaf 85214231765019)) (.fork (leaf 85214097530891) (.fork (leaf 85216110813211) (leaf 85218258296859)))) (.fork (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4374811))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 51129505521691) (.fork (leaf 703197093815532109814848192524) (leaf 4227357))) (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 18144022454287)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 708149458509379421723259224078) (leaf 18144022437905))) (.fork (leaf 18143888220177) (.fork (leaf 53328528744465) (leaf 54428308889603))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 727958917284660587363893002246)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4358439))) (.fork (leaf 4374823) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309291) (.fork (leaf 4358443) (leaf 95111044505643))) (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773)))) (.fork (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))) (.fork (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4227373) (leaf 4358445))) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 62125695672337)))) (.fork (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 31339772813363))) (.fork (leaf 33538661834773) (.fork (leaf 29140480991253) (leaf 64324987412501))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 18, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99509359501333) (.fork (leaf 99513654485043) (leaf 99513654485013))) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)))) (.fork (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 65425170161715))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 767577834835439090877182820374))) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)))) (.fork (.fork (leaf 767577834835439091427274276902) (.fork (leaf 4210999) (leaf 31339772813337))) (.fork (leaf 66524279136309) (.fork (leaf 66524279136281) (leaf 66524279119897))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67623924949019)) (.fork (leaf 33539064504365) (.fork (leaf 33538661785629) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570745373) (.fork (leaf 69823216705591) (leaf 69823216672815))) (.fork (leaf 69823216672799) (.fork (leaf 4399639) (leaf 54430456635395))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469)))) (.fork (.fork (leaf 802244386511814691661852196868) (.fork (leaf 51132995575877) (leaf 4227397))) (.fork (leaf 4309317) (.fork (leaf 4342085) (leaf 4391237))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 807196751205625974773244248070) (.fork (leaf 4276551) (leaf 50033081294923))) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))) (.fork (leaf 4342091) (.fork (leaf 4391243) (leaf 822053845287203943693542785036))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4342093)))) (.fork (.fork (leaf 4391245) (.fork (leaf 43435743043599) (leaf 52232104534031))) (.fork (leaf 61028197556239) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 4211023) (.fork (leaf 62127843434573) (leaf 44535523155985)))) (.fork (.fork (leaf 62127843434513) (.fork (leaf 62127843418129) (leaf 63227757764691))) (.fork (leaf 836910939368709852820780105746) (.fork (leaf 836910939368691838422270623762) (leaf 4325715))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391251) (.fork (leaf 64327672045589) (leaf 64327135043605))) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758))) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882073))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 51133398212635))) (.fork (leaf 67626206978075) (.fork (leaf 52232909905947) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 51133398294605) (leaf 68725718605901))) (.fork (leaf 68725987057749) (.fork (leaf 68725718556749) (leaf 51132995575837))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68725718491165) (.fork (leaf 861672762837928402911926845468) (leaf 4227421))) (.fork (leaf 4292957) (.fork (leaf 4325725) (leaf 4342109)))) (.fork (.fork (leaf 4391261) (.fork (leaf 69825364451407) (leaf 69825364418639))) (.fork (leaf 69825364353055) (.fork (leaf 4366867) (leaf 124801482793059))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124801751228515) (leaf 124802288099427)) (.fork (leaf 124801348558915) (.fork (leaf 124801751244899) (leaf 124802288115811)))) (.fork (.fork (leaf 124801751212067) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 17, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 61029942616163) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 56631493189671) (leaf 66528037642343))) (.fork (leaf 66528037642341) (.fork (leaf 891386950410702958152473182248) (leaf 70926621089897))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4358505))) (.fork (leaf 4391273) (.fork (leaf 61030076801099) (leaf 67627146567755)))) (.fork (.fork (leaf 62129722712109) (.fork (leaf 59930564993069) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 59930162339885) (leaf 68726792233005))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 69826438324271) (leaf 69826438291535)))) (.fork (.fork (leaf 70927023743087) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568))) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 4227441) (leaf 4260209))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095))) (.fork (leaf 4358513) (.fork (leaf 64329148555315) (leaf 67627683438675)))) (.fork (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 921101138278652443468940214356) (leaf 4325749))) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 69826975260727) (.fork (leaf 65428660084791) (leaf 69826975162423))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023808631) (.fork (leaf 70926621122649) (leaf 66528306077753))) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))) (.fork (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 4227449))) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358521) (.fork (leaf 69827377979507) (leaf 69827377979499))) (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739)))) (.fork (.fork (leaf 137997098901563) (.fork (leaf 137997233119347) (leaf 137997233119339))) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 70927023841403))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 70927023824991) (leaf 70927023824959)))) (.fork (.fork (leaf 70927023595583) (.fork (leaf 69827243663423) (leaf 69826438225983))) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 47, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (leaf 70927023808625) (.fork (leaf 70926889590897) (leaf 80823031193603)))) (.fork (.fork (leaf 80823165411331) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473219) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4571523) (.fork (leaf 81922811273347) (leaf 108311090339971)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 91818415939715) (leaf 91818818592899))) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4456839))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 110510650499205))) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)))) (.fork (.fork (leaf 128106594902153) (.fork (leaf 4424073) (leaf 4456841))) (.fork (leaf 111610833232003) (.fork (leaf 980510172086854270676569718796) (leaf 4440461))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113811198697607) (leaf 985462536780692576485103419406)) (.fork (leaf 131405532487823) (.fork (leaf 4489615) (leaf 79724190703633)))) (.fork (.fork (leaf 114909770817673) (.fork (leaf 88520417943569) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117110136283269) (.fork (leaf 1000309959160538700495509815316) (leaf 4424085))) (.fork (leaf 1005262323854377006304043515926) (.fork (leaf 4456855) (leaf 86322065858587)))) (.fork (.fork (leaf 87421577486363) (.fork (leaf 102814740275227) (leaf 120409073868827))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4571547) (.fork (leaf 121506840682651) (leaf 88521357615255)))) (.fork (.fork (leaf 105014166282395) (.fork (leaf 122608365592731) (leaf 123708011454623))) (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 123708011454497))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [96, 112, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141302345244833) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 127004935774343))) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 4407719) (leaf 4456871))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506023) (leaf 4555175)) (.fork (leaf 101716168335525) (.fork (leaf 92919941079177) (leaf 101716168335497)))) (.fork (.fork (leaf 128105521160359) (.fork (leaf 101716168319113) (leaf 128105521160357))) (.fork (leaf 128105521160329) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 92, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 92, 116] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 136904835539113) (leaf 4424105)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 129204361732267))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485))) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 130303739076653))) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 105015105872015))) (.fork (leaf 131404458746023) (.fork (leaf 105015105871919) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 97318524526761))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106114751783085) (.fork (leaf 132503030849709) (leaf 106114751766697))) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 1079557465668652625655670014004))) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 106115288703145))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 136901614280873) (leaf 136902151184553))) (.fork (leaf 138001528610971) (.fork (leaf 106115557187757) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139100905971885))) (.fork (leaf 139100905906333) (.fork (leaf 106115691405487) (leaf 106115691307167))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 1104319288916514748262704726078) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4522431)))) (.fork (.fork (leaf 106115691389089) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 125908377215173))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 1119166711812874212685653246020) (leaf 119311307448517)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4587973) (leaf 118211393167559))) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))) (.fork (leaf 119311441666247) (.fork (leaf 4587975) (leaf 110514274869385)))) (.fork (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 114912455598217))) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (leaf 123709622460617) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4587977))) (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 4407755) (leaf 4489675))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538827) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 123710025113807) (.fork (leaf 132507191877839) (leaf 4407759))) (.fork (leaf 4506063) (.fork (leaf 123709085573321) (leaf 132505178595529))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506252353743) (leaf 132506252353741)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (.fork (leaf 120410953392339) (leaf 133605092925651))) (.fork (leaf 133605361361107) (.fork (leaf 1153833264669805403740172337234) (leaf 4440531))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134705007206597) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412))) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 123709890961621) (.fork (leaf 136905641107669) (leaf 4440533))) (.fork (leaf 122609976631495) (.fork (leaf 122609976631447) (leaf 135804116164807))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135804653068487) (.fork (leaf 135804653068375) (leaf 1163737994057491022556762914902))) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)))) (.fork (.fork (leaf 123710025179351) (.fork (leaf 136905775325399) (leaf 123709622509781))) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 123709622509769))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136903762026697))) (.fork (leaf 136904298930377) (.fork (leaf 122610379350171) (leaf 121510733439131)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 123709890978005))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653)))) (.fork (.fork (leaf 141304224555229) (.fork (leaf 123710025195735) (leaf 123710025195727))) (.fork (leaf 123710025162959) (.fork (leaf 123710025162911) (leaf 123710025097375))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 122610245099727) (.fork (leaf 1183547452574598831010953281630) (leaf 4489695))) (.fork (leaf 123710025179297) (.fork (leaf 123709890896033) (leaf 123709622460577)))) (.fork (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424161) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 127008962797667)))) (.fork (.fork (leaf 129207986053219) (.fork (leaf 133606032564323) (leaf 129208120270947))) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 133606435217507))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (.fork (leaf 1198399711211152762293703704676) (leaf 4424165))) (.fork (leaf 4555237) (.fork (leaf 4588005) (leaf 135805726941411))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 132506789388457) (leaf 136904835899561))) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 138004750229731))) (.fork (leaf 131407411962059) (.fork (leaf 132507057873069) (leaf 139104127639725)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 139104127590573))) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507192058031) (.fork (leaf 132507191861423) (leaf 131407411798191))) (.fork (leaf 131407143362735) (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902751813742)))) (.fork (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 4456943) (leaf 4489711))) (.fork (leaf 4555247) (.fork (leaf 132507192107241) (leaf 141303419363565))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 1228113899115946189564484649072))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228113899115955198964373258352)))) (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 135805995344051)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 139104933028083) (leaf 136905641320629))) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 139104933028069))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 136905640812661)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 1242968575345848894931856703606))) (.fork (leaf 1242968575382764907675556167798) (.fork (leaf 4456951) (leaf 4522487))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 90, 58] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555255) (.fork (leaf 4588023) (leaf 1247920940039696207939779362936))) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4497955))) (.fork (leaf 4522489) (.fork (leaf 4588025) (leaf 139105067229403))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163867))) (.fork (leaf 139105067163835) (.fork (leaf 139105067163771) (leaf 139105067032699)))) (.fork (.fork (leaf 139105066770555) (.fork (leaf 138005018534011) (leaf 138005018271867))) (.fork (leaf 138004481663099) (.fork (leaf 139105067245805) (leaf 139105067245789))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)) (.fork (leaf 4465183) (.fork (leaf 4522493) (leaf 4432411)))) (.fork (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224751809))) (.fork (leaf 141304224686305) (.fork (leaf 141304224686273) (leaf 141304224555201))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745))) (.fork (leaf 141303419248833) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (.fork (leaf 1171471) (leaf 1220629))) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))) (.fork (leaf 1400875) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (.fork (leaf 1597507) (leaf 1613893))) (.fork (leaf 1630279) (.fork (leaf 1663051) (leaf 1679437))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1892455))) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 47 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1974385) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))) (.fork (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 137998441078801))) (.fork (leaf 138003004481621) (.fork (leaf 138003138699351) (leaf 1204235))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 0 8 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1204363) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 12885426187))) (.fork (leaf 12886040640) (.fork (leaf 548875) (leaf 1138755))))) :=
  ⟨⟨⟨(jointC h 4 1 8 1 (by decide)),⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 26 0 (by decide)),⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩,⟨(jointC h 4 1 31 0 (by decide)),⟨(jointC h 4 0 32 0 (by decide)),(jointC h 4 1 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13825064971))) (.fork (leaf 14228217940) (.fork (leaf 14362435670) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 16644137080) (leaf 16912449547))) (.fork (leaf 16912572540) (.fork (leaf 10201751576) (leaf 1204259))))) :=
  ⟨⟨⟨(jointC h 4 0 35 0 (by decide)),⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩,⟨(jointC h 4 1 41 0 (by decide)),⟨(jointC h 4 1 42 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 55 0 (by decide)),⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1335443) (.fork (leaf 11678146606) (leaf 12080799796))) (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422977096) (leaf 13825630286))) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696))))) :=
  ⟨⟨⟨(jointC h 8 1 16 1 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩,⟨(jointC h 8 1 26 0 (by decide)),⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 32 1 (by decide)),⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩,⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16644202616) (.fork (leaf 16912638076) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 105563317338136) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 113259898847256))))) :=
  ⟨⟨⟨(jointC h 8 1 59 0 (by decide)),⟨(jointC h 8 1 61 0 (by decide)),(jointC h 11 0 16 0 (by decide))⟩⟩,⟨(jointC h 11 0 16 1 (by decide)),⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 26 0 (by decide)),⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩⟩,⟨(jointC h 11 0 32 1 (by decide)),⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 131951596797976))) (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12214255651))) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 548899))))) :=
  ⟨⟨⟨(jointC h 11 0 41 0 (by decide)),⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 55 0 (by decide))⟩⟩,⟨(jointC h 11 0 59 0 (by decide)),⟨(jointC h 11 0 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩⟩,⟨(jointC h 16 0 31 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13825064995) (.fork (leaf 14227767331) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206))))) :=
  ⟨⟨⟨(jointC h 16 1 32 0 (by decide)),⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩,⟨(jointC h 16 0 38 0 (by decide)),⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 55 0 (by decide)),⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩⟩,⟨(jointC h 16 0 61 0 (by decide)),⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 116559910174766)))) (.fork (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 13087703092))))) :=
  ⟨⟨⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩,⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 55 0 (by decide)),⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩,⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 117659824472116) (.fork (leaf 131953475846196) (leaf 136351522422836)))) (.fork (.fork (leaf 138550545711156) (.fork (leaf 105565330604086) (leaf 12214362166))) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 116560447045686))))) :=
  ⟨⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 61 0 (by decide)),⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩⟩,⟨(jointC h 26 0 35 0 (by decide)),⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117659958689846) (.fork (leaf 131953610063926) (leaf 136351656640566))) (.fork (leaf 138550679928886) (.fork (leaf 12885450816) (leaf 13087801408)))) (.fork (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (leaf 117660629778496) (.fork (leaf 131954281152576) (leaf 136352327729216))))) :=
  ⟨⟨⟨(jointC h 26 0 42 0 (by decide)),⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩⟩,⟨(jointC h 26 0 61 0 (by decide)),⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩,⟨(jointC h 31 0 42 0 (by decide)),⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138551351017536) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13825065027) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 16912449603))))) :=
  ⟨⟨⟨(jointC h 31 0 61 0 (by decide)),⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 42 0 (by decide)),⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩,⟨(jointC h 32 0 59 0 (by decide)),⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16913031292) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (leaf 117661166649416) (.fork (leaf 131954818023496) (leaf 136352864600136)))) (.fork (.fork (leaf 138551887888456) (.fork (leaf 131955220676686) (leaf 136353267253326))) (.fork (leaf 138552290541646) (.fork (leaf 131955623329876) (leaf 136353669906516))))) :=
  ⟨⟨⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩,⟨(jointC h 35 0 42 0 (by decide)),⟨(jointC h 35 0 55 0 (by decide)),(jointC h 35 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 61 0 (by decide)),⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩⟩,⟨(jointC h 38 0 61 0 (by decide)),⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138552693194836) (leaf 131955757547606)) (.fork (leaf 136353804124246) (.fork (leaf 138552827412566) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2236427))) (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2531339))))) :=
  ⟨⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩,⟨(jointC h 42 0 59 0 (by decide)),⟨(jointC h 42 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 55 0 61 0 (by decide)),⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2727947) (.fork (leaf 2728075) (leaf 3022859))) (.fork (leaf 3022987) (.fork (leaf 3088395) (leaf 3121291)))) (.fork (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3530891))) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3743883))))) :=
  ⟨⟨⟨(endpointC h 4 0 37 0 (by decide)),⟨(endpointC h 4 1 37 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩,⟨(endpointC h 4 1 55 0 (by decide)),⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 19 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩,⟨(endpointC h 4 0 31 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940491) (.fork (leaf 4071435) (leaf 4071563))) (.fork (leaf 4137099) (.fork (leaf 2236563) (leaf 2302099)))) (.fork (.fork (leaf 2482323) (.fork (leaf 2531475) (leaf 2547859))) (.fork (leaf 2728083) (.fork (leaf 2793619) (leaf 2810003))))) :=
  ⟨⟨⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩,⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 22 0 (by decide)),⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 26 0 (by decide))⟩⟩,⟨(endpointC h 8 1 37 0 (by decide)),⟨(endpointC h 8 1 41 0 (by decide)),(endpointC h 8 1 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3022995) (.fork (leaf 3088531) (leaf 3121299))) (.fork (leaf 3137683) (.fork (leaf 3481747) (leaf 3514515)))) (.fork (.fork (leaf 3530899) (.fork (leaf 3580051) (leaf 3678355))) (.fork (leaf 3743891) (.fork (leaf 3793043) (leaf 3842195))))) :=
  ⟨⟨⟨(endpointC h 8 1 55 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩,⟨(endpointC h 8 1 62 0 (by decide)),⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 21 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 22 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩,⟨(endpointC h 8 1 35 1 (by decide)),⟨(endpointC h 8 1 38 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3858579) (leaf 3940499)) (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 4169875)))) (.fork (.fork (leaf 18321965080) (.fork (leaf 20737884184) (leaf 22348496920))) (.fork (leaf 24764416024) (.fork (leaf 25301286936) (leaf 25569722392))))) :=
  ⟨⟨⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩,⟨(endpointC h 8 1 55 1 (by decide)),⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 7 0 (by decide)),⟨(endpointC h 11 0 25 0 (by decide)),(endpointC h 11 0 37 0 (by decide))⟩⟩,⟨(endpointC h 11 0 55 0 (by decide)),⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25703940120) (.fork (leaf 28522512408) (leaf 28925165592))) (.fork (leaf 30133125144) (.fork (leaf 30669996056) (leaf 31072649240)))) (.fork (.fork (leaf 32280608792) (.fork (leaf 33354350616) (leaf 33891221528))) (.fork (leaf 34159656984) (.fork (leaf 2236451) (leaf 2236579))))) :=
  ⟨⟨⟨(endpointC h 11 0 62 0 (by decide)),⟨(endpointC h 11 0 19 1 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩⟩,⟨(endpointC h 11 0 31 1 (by decide)),⟨(endpointC h 11 0 35 1 (by decide)),(endpointC h 11 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 47 1 (by decide)),⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 11 0 59 1 (by decide))⟩⟩,⟨(endpointC h 11 0 61 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2301987) (.fork (leaf 2465827) (leaf 2531363))) (.fork (leaf 2547747) (.fork (leaf 2727971) (leaf 3022883)))) (.fork (.fork (leaf 3023011) (.fork (leaf 3088419) (leaf 3481635))) (.fork (leaf 3481763) (.fork (leaf 3530915) (leaf 3678243))))) :=
  ⟨⟨⟨(endpointC h 16 0 11 0 (by decide)),⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩,⟨(endpointC h 16 0 26 0 (by decide)),⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 55 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678371) (.fork (leaf 3743779) (leaf 3940387))) (.fork (leaf 3940515) (.fork (leaf 4071459) (leaf 4071587)))) (.fork (.fork (leaf 4136995) (.fork (leaf 4137123) (leaf 18322145326))) (.fork (leaf 20738064430) (.fork (leaf 20872282158) (leaf 22348677166))))) :=
  ⟨⟨⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 0 35 1 (by decide)),(endpointC h 16 0 47 1 (by decide))⟩⟩,⟨(endpointC h 16 1 47 1 (by decide)),⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 59 1 (by decide)),⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩,⟨(endpointC h 22 0 25 0 (by decide)),⟨(endpointC h 22 0 26 0 (by decide)),(endpointC h 22 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764596270) (.fork (leaf 25301467182) (leaf 25569902638))) (.fork (leaf 28522692654) (.fork (leaf 30133305390) (leaf 30670176302)))) (.fork (.fork (leaf 32280789038) (.fork (leaf 33354530862) (leaf 33891401774))) (.fork (leaf 34159837230) (.fork (leaf 18322194484) (leaf 20335460404))))) :=
  ⟨⟨⟨(endpointC h 22 0 55 0 (by decide)),⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩⟩,⟨(endpointC h 22 0 19 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 47 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩,⟨(endpointC h 22 0 61 1 (by decide)),⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20872331316) (.fork (leaf 23019814964) (leaf 24764645428))) (.fork (leaf 25301516340) (.fork (leaf 25569951796) (leaf 28522741812)))) (.fork (.fork (leaf 30133354548) (.fork (leaf 30670225460) (leaf 31072878644))) (.fork (leaf 32280838196) (.fork (leaf 33354580020) (leaf 33891450932))))) :=
  ⟨⟨⟨(endpointC h 25 0 26 0 (by decide)),⟨(endpointC h 25 0 42 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩,⟨(endpointC h 25 0 59 0 (by decide)),⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 31 1 (by decide)),⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 38 1 (by decide))⟩⟩,⟨(endpointC h 25 0 47 1 (by decide)),⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322210870) (.fork (leaf 20738129974) (leaf 22348742710))) (.fork (leaf 23019831350) (.fork (leaf 24764661814) (leaf 25301532726)))) (.fork (.fork (leaf 28522758198) (.fork (leaf 30133370934) (leaf 30670241846))) (.fork (leaf 32280854582) (.fork (leaf 33354596406) (leaf 33891467318))))) :=
  ⟨⟨⟨(endpointC h 26 0 7 0 (by decide)),⟨(endpointC h 26 0 25 0 (by decide)),(endpointC h 26 0 37 0 (by decide))⟩⟩,⟨(endpointC h 26 0 42 0 (by decide)),⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 19 1 (by decide)),⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩⟩,⟨(endpointC h 26 0 47 1 (by decide)),⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322292800) (.fork (leaf 18859163712) (leaf 20872429632))) (.fork (leaf 22348824640) (.fork (leaf 23019913280) (leaf 24764743744)))) (.fork (.fork (leaf 25301614656) (.fork (leaf 28522840128) (leaf 28925493312))) (.fork (leaf 30133452864) (.fork (leaf 30670323776) (leaf 31072976960))))) :=
  ⟨⟨⟨(endpointC h 31 0 7 0 (by decide)),⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 26 0 (by decide))⟩⟩,⟨(endpointC h 31 0 37 0 (by decide)),⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 59 0 (by decide)),⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩⟩,⟨(endpointC h 31 0 31 1 (by decide)),⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31475630144) (leaf 32280936512)) (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 34159984704)))) (.fork (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2302019))) (.fork (leaf 2531395) (.fork (leaf 2728003) (leaf 2728131))))) :=
  ⟨⟨⟨(endpointC h 31 0 41 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩⟩,⟨(endpointC h 32 0 25 0 (by decide)),⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 1 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2809923) (.fork (leaf 3022915) (leaf 3023043))) (.fork (leaf 3088451) (.fork (leaf 3481667) (leaf 3481795)))) (.fork (.fork (leaf 3530947) (.fork (leaf 3678275) (leaf 3678403))) (.fork (leaf 3743939) (.fork (leaf 3940419) (leaf 3940547))))) :=
  ⟨⟨⟨(endpointC h 32 0 42 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩,⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4137027))) (.fork (leaf 4137155) (.fork (leaf 17517051976) (leaf 18322358344)))) (.fork (.fork (leaf 18859229256) (.fork (leaf 19127664712) (leaf 19261882440))) (.fork (leaf 20738277448) (.fork (leaf 20872495176) (leaf 22348890184))))) :=
  ⟨⟨⟨(endpointC h 32 0 55 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 0 59 1 (by decide))⟩⟩,⟨(endpointC h 32 1 59 1 (by decide)),⟨(endpointC h 35 0 1 0 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 11 0 (by decide)),⟨(endpointC h 35 0 13 0 (by decide)),(endpointC h 35 0 14 0 (by decide))⟩⟩,⟨(endpointC h 35 0 25 0 (by decide)),⟨(endpointC h 35 0 26 0 (by decide)),(endpointC h 35 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22483107912) (.fork (leaf 24764809288) (leaf 25301680200))) (.fork (leaf 25570115656) (.fork (leaf 25704333384) (leaf 28522905672)))) (.fork (.fork (leaf 28925558856) (.fork (leaf 29328212040) (leaf 30133518408))) (.fork (leaf 32281002056) (.fork (leaf 33354743880) (leaf 33891614792))))) :=
  ⟨⟨⟨(endpointC h 35 0 38 0 (by decide)),⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩⟩,⟨(endpointC h 35 0 61 0 (by decide)),⟨(endpointC h 35 0 62 0 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 22 1 (by decide)),⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩,⟨(endpointC h 35 0 47 1 (by decide)),⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34160050248) (leaf 18322407502)) (.fork (leaf 20335673422) (.fork (leaf 20738326606) (leaf 20872544334)))) (.fork (.fork (leaf 22348939342) (.fork (leaf 24764858446) (leaf 25301729358))) (.fork (leaf 28522954830) (.fork (leaf 30133567566) (leaf 30670438478))))) :=
  ⟨⟨⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩,⟨(endpointC h 38 0 22 0 (by decide)),⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 26 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 37 0 (by decide)),⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩⟩,⟨(endpointC h 38 0 19 1 (by decide)),⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354793038) (.fork (leaf 33891663950) (leaf 18322456660))) (.fork (leaf 20872593492) (.fork (leaf 25570213972) (leaf 28523003988)))) (.fork (.fork (leaf 30133616724) (.fork (leaf 33354842196) (leaf 33891713108))) (.fork (leaf 18322473046) (.fork (leaf 24764923990) (leaf 28523020374))))) :=
  ⟨⟨⟨(endpointC h 38 0 55 1 (by decide)),⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩,⟨(endpointC h 41 0 26 0 (by decide)),⟨(endpointC h 41 0 61 0 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 31 1 (by decide)),⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩⟩,⟨(endpointC h 42 0 7 0 (by decide)),⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133633110) (.fork (leaf 30670504022) (leaf 33354858582))) (.fork (leaf 33891729494) (.fork (leaf 17517379696) (leaf 18322686064)))) (.fork (.fork (leaf 18859556976) (.fork (leaf 19127992432) (leaf 20335951984))) (.fork (leaf 20738605168) (.fork (leaf 20872822896) (leaf 22349217904))))) :=
  ⟨⟨⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 42 0 35 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩,⟨(endpointC h 42 0 59 1 (by decide)),⟨(endpointC h 55 0 1 0 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 11 0 (by decide)),⟨(endpointC h 55 0 13 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩⟩,⟨(endpointC h 55 0 25 0 (by decide)),⟨(endpointC h 55 0 26 0 (by decide)),(endpointC h 55 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22483435632) (.fork (leaf 23020306544) (leaf 25302007920))) (.fork (leaf 25570443376) (.fork (leaf 25704661104) (leaf 26241532016)))) (.fork (.fork (leaf 28523233392) (.fork (leaf 29328539760) (leaf 30133846128))) (.fork (leaf 30670717040) (.fork (leaf 31073370224) (leaf 31476023408))))) :=
  ⟨⟨⟨(endpointC h 55 0 38 0 (by decide)),⟨(endpointC h 55 0 42 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩,⟨(endpointC h 55 0 61 0 (by decide)),⟨(endpointC h 55 0 62 0 (by decide)),(endpointC h 55 0 2 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 19 1 (by decide)),⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩⟩,⟨(endpointC h 55 0 35 1 (by decide)),⟨(endpointC h 55 0 38 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31610241136) (leaf 32281329776)) (.fork (leaf 32549765232) (.fork (leaf 33355071600) (leaf 33891942512)))) (.fork (.fork (leaf 34160377968) (.fork (leaf 17517445240) (leaf 18322751608))) (.fork (leaf 18859622520) (.fork (leaf 20738670712) (leaf 20872888440))))) :=
  ⟨⟨⟨(endpointC h 55 0 42 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩,⟨(endpointC h 55 0 49 1 (by decide)),⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 61 1 (by decide)),⟨(endpointC h 59 0 1 0 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩⟩,⟨(endpointC h 59 0 11 0 (by decide)),⟨(endpointC h 59 0 25 0 (by decide)),(endpointC h 59 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22349283448) (.fork (leaf 23020372088) (leaf 24765202552))) (.fork (leaf 25570508920) (.fork (leaf 28523298936) (leaf 28925952120)))) (.fork (.fork (leaf 30133911672) (.fork (leaf 30670782584) (leaf 31476088952))) (.fork (leaf 32281395320) (.fork (leaf 32549830776) (leaf 33355137144))))) :=
  ⟨⟨⟨(endpointC h 59 0 37 0 (by decide)),⟨(endpointC h 59 0 42 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩⟩,⟨(endpointC h 59 0 61 0 (by decide)),⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 31 1 (by decide)),⟨(endpointC h 59 0 35 1 (by decide)),(endpointC h 59 0 41 1 (by decide))⟩⟩,⟨(endpointC h 59 0 47 1 (by decide)),⟨(endpointC h 59 0 49 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34160443512) (.fork (leaf 18322784380) (leaf 18859655292))) (.fork (leaf 20336050300) (.fork (leaf 20738703484) (leaf 20872921212)))) (.fork (.fork (leaf 22349316220) (.fork (leaf 24765235324) (leaf 25302106236))) (.fork (leaf 28523331708) (.fork (leaf 28925984892) (leaf 30133944444))))) :=
  ⟨⟨⟨(endpointC h 59 0 61 1 (by decide)),⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩⟩,⟨(endpointC h 61 0 22 0 (by decide)),⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 26 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 37 0 (by decide)),⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩⟩,⟨(endpointC h 61 0 19 1 (by decide)),⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30670815356) (.fork (leaf 31073468540) (leaf 31476121724))) (.fork (leaf 31610339452) (.fork (leaf 32281428092) (leaf 33355169916)))) (.fork (.fork (leaf 33892040828) (.fork (leaf 46574649350) (leaf 7586487))) (.fork (leaf 46708883464) (.fork (leaf 7881631) (leaf 7881401))))) :=
  ⟨⟨⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 41 1 (by decide))⟩⟩,⟨(endpointC h 61 0 42 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 59 1 (by decide)),⟨(missingC h 2 (by decide)),(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 2 (by decide))⟩⟩,⟨(missingC h 3 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 3 1 (by decide) (by decide)),(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46843117578) (.fork (leaf 8176315) (leaf 67116753595))) (.fork (leaf 46977351692) (.fork (leaf 8471527) (leaf 8487913)))) (.fork (.fork (leaf 69667201725) (.fork (leaf 8766475) (leaf 8782861))) (.fork (leaf 8799247) (.fork (leaf 9061423) (leaf 9077809))))) :=
  ⟨⟨⟨(missingC h 4 (by decide)),⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 4 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 2 (by decide))⟩⟩,⟨(missingC h 5 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 1 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 2 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 3 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 1 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 2 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 3 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 1 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 2 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 9094195) (.fork (leaf 47380054034) (leaf 76781609667))) (.fork (leaf 76915843779) (.fork (leaf 77050077891) (leaf 9667705)))) (.fork (.fork (leaf 9684091) (.fork (leaf 9700477) (leaf 9962653))) (.fork (leaf 9979039) (.fork (leaf 9995425) (leaf 10257601))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 3 (by decide) (by decide)),⟨(missingC h 8 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 2 (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 3 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 4 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 2 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 3 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 2 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 3 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 2 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10273987) (.fork (leaf 10290373) (leaf 10552549))) (.fork (leaf 10568935) (.fork (leaf 10585321) (leaf 10847497)))) (.fork (.fork (leaf 10863883) (.fork (leaf 10880269) (leaf 48185458718))) (.fork (leaf 91413127887) (.fork (leaf 91547361999) (leaf 91681596111))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 3 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 2 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 3 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 2 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 3 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 4 (by decide) (by decide)),(missingC h 14 (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 3 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 4 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11453779) (.fork (leaf 11470165) (leaf 11486551))) (.fork (leaf 48453926946) (.fork (leaf 96379790035) (leaf 96514024147)))) (.fork (.fork (leaf 96648258259) (.fork (leaf 48588161060) (leaf 12060061))) (.fork (leaf 12076447) (.fork (leaf 99064472277) (leaf 99198706389))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 3 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 5 (by decide) (by decide))⟩⟩,⟨(missingC h 16 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 4 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 5 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 6 (by decide)),⟨(missingC h 17 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 4 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 5 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 6 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48722395174) (leaf 12355009)) (.fork (leaf 12371395) (.fork (leaf 12387781) (leaf 12404167)))) (.fork (.fork (leaf 101749154519) (.fork (leaf 12649957) (leaf 12666343))) (.fork (leaf 12682729) (.fork (leaf 12699115) (leaf 12715501))))) :=
  ⟨⟨⟨(missingC h 18 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 4 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 5 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 7 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 8 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 5 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 6 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 8 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48990863402) (.fork (leaf 12961291) (leaf 106178880219))) (.fork (leaf 12977677) (.fork (leaf 12994063) (leaf 106715816667)))) (.fork (.fork (leaf 13256239) (.fork (leaf 13272625) (leaf 13289011))) (.fork (leaf 13321783) (.fork (leaf 13551187) (leaf 13567573))))) :=
  ⟨⟨⟨(missingC h 20 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 5 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 5 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 6 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 7 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 9 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 5 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 7 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 6 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13583959) (.fork (leaf 13616731) (leaf 49393565744))) (.fork (leaf 113561756385) (.fork (leaf 113695990497) (leaf 113830224609)))) (.fork (.fork (leaf 13911679) (.fork (leaf 14157469) (leaf 14173855))) (.fork (leaf 14190241) (.fork (leaf 14206627) (leaf 14452417))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 7 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 9 (by decide) (by decide)),(missingC h 23 (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 6 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 7 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 8 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 7 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 8 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 6 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14468803) (.fork (leaf 14485189) (leaf 14501575))) (.fork (leaf 14747365) (.fork (leaf 14763751) (leaf 14780137)))) (.fork (.fork (leaf 14796523) (.fork (leaf 15042313) (leaf 15058699))) (.fork (leaf 15075085) (.fork (leaf 15091471) (leaf 50064736314))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 7 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 9 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 6 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 8 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 7 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 8 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 9 (by decide) (by decide)),(missingC h 28 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125777060587) (leaf 125911294699)) (.fork (leaf 126045528811) (.fork (leaf 126179762923) (leaf 50198970428)))) (.fork (.fork (leaf 15648595) (.fork (leaf 15664981) (leaf 128327508717))) (.fork (leaf 15681367) (.fork (leaf 128730211053) (leaf 15943543))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 7 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 8 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 9 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 10 (by decide)),(missingC h 29 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 7 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 8 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 8 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 9 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 11 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 7 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 15959929) (.fork (leaf 15976315) (leaf 16009087))) (.fork (leaf 16238491) (.fork (leaf 16254877) (leaf 16271263)))) (.fork (.fork (leaf 16304035) (.fork (leaf 50601672770) (leaf 135576150771))) (.fork (leaf 135710384883) (.fork (leaf 135844618995) (leaf 136113087219))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 8 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 11 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 7 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 9 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 11 (by decide) (by decide)),⟨(missingC h 32 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 8 (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 9 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 10 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 12 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 50735906884) (.fork (leaf 16844773) (leaf 16861159))) (.fork (leaf 16877545) (.fork (leaf 138260833013) (leaf 16910317)))) (.fork (.fork (leaf 50870140998) (.fork (leaf 17139721) (leaf 140542812919))) (.fork (leaf 17172493) (.fork (leaf 140677047031) (leaf 17205265))))) :=
  ⟨⟨⟨(missingC h 33 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 9 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 10 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 33 10 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 12 (by decide) (by decide))⟩⟩⟩,⟨⟨(missingC h 34 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 8 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 9 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 10 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 10 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 12 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 51004375112) (.fork (leaf 142959026937) (leaf 17467441))) (.fork (leaf 143093261049) (.fork (leaf 143227495161) (leaf 17500213)))) (.fork (.fork (leaf 17746003) (.fork (leaf 17762389) (leaf 17778775))) (.fork (leaf 17795161) (.fork (leaf 18040951) (leaf 18057337))))) :=
  ⟨⟨⟨(missingC h 35 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 35 9 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 10 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 35 10 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 35 11 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 12 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 11 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 12 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 10 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18073723) (leaf 18090109)) (.fork (leaf 18335899) (.fork (leaf 18352285) (leaf 18368671)))) (.fork (.fork (leaf 18385057) (.fork (leaf 18630847) (leaf 18647233))) (.fork (leaf 18663619) (.fork (leaf 18680005) (leaf 51675545682))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 12 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 11 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 12 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 10 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 11 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 12 (by decide) (by decide)),(missingC h 40 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18942181) (.fork (leaf 155174331139) (leaf 18958567))) (.fork (leaf 155308565251) (.fork (leaf 18974953) (leaf 19237129)))) (.fork (.fork (leaf 19253515) (.fork (leaf 19269901) (leaf 19532077))) (.fork (leaf 19548463) (.fork (leaf 19564849) (leaf 52078248024))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 10 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 10 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 11 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 11 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 10 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 11 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 10 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 11 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 12 (by decide) (by decide)),(missingC h 43 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19827025) (.fork (leaf 19843411) (leaf 162557207305))) (.fork (leaf 162825675529) (.fork (leaf 52212482138) (leaf 20138359)))) (.fork (.fork (leaf 164973421323) (.fork (leaf 165107655435) (leaf 165376123659))) (.fork (leaf 52346716252) (.fork (leaf 20433307) (leaf 20449693))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 10 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 11 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 11 (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 13 (by decide)),⟨(missingC h 44 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 44 11 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 11 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 12 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 14 (by decide))⟩⟩,⟨(missingC h 45 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 12 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 167523869453) (.fork (leaf 167658103565) (leaf 167926571789))) (.fork (leaf 52480950366) (.fork (leaf 20744641) (leaf 169940083471)))) (.fork (.fork (leaf 20761027) (.fork (leaf 20793799) (leaf 21039589))) (.fork (leaf 21055975) (.fork (leaf 21088747) (leaf 21334537))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 45 12 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 45 13 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 45 15 (by decide))⟩⟩,⟨(missingC h 46 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 12 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 12 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 12 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 12 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21350923) (.fork (leaf 21383695) (leaf 52883652708))) (.fork (leaf 177322959637) (.fork (leaf 177457193749) (leaf 21678643)))) (.fork (.fork (leaf 21940819) (.fork (leaf 21957205) (leaf 21973591))) (.fork (leaf 53152120936) (.fork (leaf 22235767) (leaf 22252153))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 15 (by decide) (by decide)),(missingC h 49 (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 13 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 14 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 15 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 14 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 15 (by decide) (by decide))⟩⟩,⟨(missingC h 51 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 182289621785) (.fork (leaf 22268539) (leaf 53286355050))) (.fork (leaf 184705835803) (.fork (leaf 184840069915) (leaf 184974304027)))) (.fork (.fork (leaf 53420589164) (.fork (leaf 22842049) (leaf 187256283933))) (.fork (leaf 22874821) (.fork (leaf 187390518045) (leaf 53554823278))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 15 (by decide) (by decide)),(missingC h 52 (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 14 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 15 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide))⟩⟩⟩,⟨⟨(missingC h 53 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 14 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 15 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide)),(missingC h 54 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 189672497951) (.fork (leaf 23169769) (leaf 189806732063))) (.fork (leaf 53689057392) (.fork (leaf 23464717) (leaf 192222946081)))) (.fork (.fork (leaf 192357180193) (.fork (leaf 53823291506) (leaf 194773394211))) (.fork (leaf 194907628323) (.fork (leaf 24070999) (leaf 24087385))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 15 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide))⟩⟩,⟨(missingC h 55 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 16 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 55 16 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide)),⟨(missingC h 56 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54091759734) (.fork (leaf 24365947) (leaf 24382333))) (.fork (leaf 199740056359) (.fork (leaf 54225993848) (leaf 24677281)))) (.fork (.fork (leaf 202156270377) (.fork (leaf 24972229) (leaf 25267177))) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))) :=
  ⟨⟨⟨(missingC h 58 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide)),⟨(missingC h 59 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72022507970563) (.fork (leaf 638797008801739530532833755139) (leaf 4210947)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 11545476112387))) (.fork (leaf 37933755179011) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4227333) (leaf 4243717))) (.fork (leaf 4309253) (.fork (leaf 4342021) (leaf 8246941245443)))))) (.fork (.fork (.fork (.fork (leaf 12644987756547) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 13745036271623) (leaf 13745036271621))) (.fork (leaf 653673446877058986332691415044) (.fork (leaf 18143619719177) (leaf 4227337))))) (.fork (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (leaf 43431850270727) (.fork (leaf 43432789811215) (leaf 43433863553039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 26940249612303)))) (.fork (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 29139004497941)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)))))) (.fork (.fork (.fork (.fork (leaf 31339638366229) (.fork (leaf 4374805) (leaf 30238650343447))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 31339772583959) (.fork (leaf 18143619768341) (leaf 13745439023113))) (.fork (leaf 48930482233367) (.fork (leaf 31337759301641) (leaf 48930482233365))))) (.fork (.fork (.fork (leaf 48929945329673) (.fork (leaf 48932092846089) (leaf 693292364427837485998026162184))) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))) (.fork (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 66526426636313))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 85214231765019)) (.fork (leaf 85214097530891) (.fork (leaf 85216110813211) (leaf 85218258296859)))) (.fork (.fork (leaf 85218258313243) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4374811))))) (.fork (.fork (.fork (leaf 51129505521691) (.fork (leaf 703197093815532109814848192524) (leaf 4227357))) (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 18144022454287)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 708149458509379421723259224078) (leaf 18144022437905))) (.fork (leaf 18143888220177) (.fork (leaf 53328528744465) (leaf 54428308889603)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 727958917284660587363893002246)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4358439))) (.fork (leaf 4374823) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882))))) (.fork (.fork (.fork (leaf 4309291) (.fork (leaf 4358443) (leaf 95111044505643))) (.fork (leaf 95110776053797) (.fork (leaf 95111849812011) (leaf 95110776053773)))) (.fork (.fork (leaf 95115071037483) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453)))) (.fork (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4227373) (leaf 4358445))) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 62125695672337)))) (.fork (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 31339772813363))) (.fork (leaf 33538661834773) (.fork (leaf 29140480991253) (leaf 64324987412501)))))) (.fork (.fork (.fork (.fork (leaf 99509359501333) (.fork (leaf 99513654485043) (leaf 99513654485013))) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)))) (.fork (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 65425170161715))))) (.fork (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 767577834835439090877182820374))) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)))) (.fork (.fork (leaf 767577834835439091427274276902) (.fork (leaf 4210999) (leaf 31339772813337))) (.fork (leaf 66524279136309) (.fork (leaf 66524279136281) (leaf 66524279119897))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67623924949019)) (.fork (leaf 33539064504365) (.fork (leaf 33538661785629) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570745373) (.fork (leaf 69823216705591) (leaf 69823216672815))) (.fork (leaf 69823216672799) (.fork (leaf 4399639) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469)))) (.fork (.fork (leaf 802244386511814691661852196868) (.fork (leaf 51132995575877) (leaf 4227397))) (.fork (leaf 4309317) (.fork (leaf 4342085) (leaf 4391237)))))) (.fork (.fork (.fork (.fork (leaf 807196751205625974773244248070) (.fork (leaf 4276551) (leaf 50033081294923))) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))) (.fork (leaf 4342091) (.fork (leaf 4391243) (leaf 822053845287203943693542785036))))) (.fork (.fork (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4342093)))) (.fork (.fork (leaf 4391245) (.fork (leaf 43435743043599) (leaf 52232104534031))) (.fork (leaf 61028197556239) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 4211023) (.fork (leaf 62127843434573) (leaf 44535523155985)))) (.fork (.fork (leaf 62127843434513) (.fork (leaf 62127843418129) (leaf 63227757764691))) (.fork (leaf 836910939368709852820780105746) (.fork (leaf 836910939368691838422270623762) (leaf 4325715))))) (.fork (.fork (.fork (leaf 4391251) (.fork (leaf 64327672045589) (leaf 64327135043605))) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 846815668756377456688769843222) (.fork (leaf 846815668756404478836625522710) (leaf 846815668756404478836625522758))) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882073)))))) (.fork (.fork (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 51133398212635))) (.fork (leaf 67626206978075) (.fork (leaf 52232909905947) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 51133398294605) (leaf 68725718605901))) (.fork (leaf 68725987057749) (.fork (leaf 68725718556749) (leaf 51132995575837))))) (.fork (.fork (.fork (leaf 68725718491165) (.fork (leaf 861672762837928402911926845468) (leaf 4227421))) (.fork (leaf 4292957) (.fork (leaf 4325725) (leaf 4342109)))) (.fork (.fork (leaf 4391261) (.fork (leaf 69825364451407) (leaf 69825364418639))) (.fork (leaf 69825364353055) (.fork (leaf 4366867) (leaf 124801482793059)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124801751228515) (leaf 124802288099427)) (.fork (leaf 124801348558915) (.fork (leaf 124801751244899) (leaf 124802288115811)))) (.fork (.fork (leaf 124801751212067) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267))))) (.fork (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 61029942616163) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 56631493189671) (leaf 66528037642343))) (.fork (leaf 66528037642341) (.fork (leaf 891386950410702958152473182248) (leaf 70926621089897)))))) (.fork (.fork (.fork (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4358505))) (.fork (leaf 4391273) (.fork (leaf 61030076801099) (leaf 67627146567755)))) (.fork (.fork (leaf 62129722712109) (.fork (leaf 59930564993069) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 59930162339885) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 69826438324271) (leaf 69826438291535)))) (.fork (.fork (leaf 70927023743087) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568))) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 4227441) (leaf 4260209))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095))) (.fork (leaf 4358513) (.fork (leaf 64329148555315) (leaf 67627683438675)))) (.fork (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 921101138278652443468940214356) (leaf 4325749))) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 69826975260727) (.fork (leaf 65428660084791) (leaf 69826975162423)))))) (.fork (.fork (.fork (.fork (leaf 70927023808631) (.fork (leaf 70926621122649) (leaf 66528306077753))) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))) (.fork (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 4227449))) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (.fork (leaf 69827377979507) (leaf 69827377979499))) (.fork (leaf 69827377979483) (.fork (leaf 69827377979451) (leaf 137997233135739)))) (.fork (.fork (leaf 137997098901563) (.fork (leaf 137997233119347) (leaf 137997233119339))) (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 70927023841403)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (.fork (leaf 70927023824991) (leaf 70927023824959)))) (.fork (.fork (leaf 70927023595583) (.fork (leaf 69827243663423) (leaf 69826438225983))) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (leaf 70927023808625) (.fork (leaf 70926889590897) (leaf 80823031193603)))) (.fork (.fork (leaf 80823165411331) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4571523) (.fork (leaf 81922811273347) (leaf 108311090339971)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 91818415939715) (leaf 91818818592899))) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4456839))))) (.fork (.fork (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 110510650499205))) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)))) (.fork (.fork (leaf 128106594902153) (.fork (leaf 4424073) (leaf 4456841))) (.fork (leaf 111610833232003) (.fork (leaf 980510172086854270676569718796) (leaf 4440461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198697607) (leaf 985462536780692576485103419406)) (.fork (leaf 131405532487823) (.fork (leaf 4489615) (leaf 79724190703633)))) (.fork (.fork (leaf 114909770817673) (.fork (leaf 88520417943569) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 117110136283269) (.fork (leaf 1000309959160538700495509815316) (leaf 4424085))) (.fork (leaf 1005262323854377006304043515926) (.fork (leaf 4456855) (leaf 86322065858587)))) (.fork (.fork (leaf 87421577486363) (.fork (leaf 102814740275227) (leaf 120409073868827))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4571547) (.fork (leaf 121506840682651) (leaf 88521357615255)))) (.fork (.fork (leaf 105014166282395) (.fork (leaf 122608365592731) (leaf 123708011454623))) (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 123708011454497))))) (.fork (.fork (.fork (leaf 141302345244833) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 127004935774343))) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 4407719) (leaf 4456871)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506023) (leaf 4555175)) (.fork (leaf 101716168335525) (.fork (leaf 92919941079177) (leaf 101716168335497)))) (.fork (.fork (leaf 128105521160359) (.fork (leaf 101716168319113) (leaf 128105521160357))) (.fork (leaf 128105521160329) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 136904835539113) (leaf 4424105)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 129204361732267)))))) (.fork (.fork (.fork (.fork (leaf 95119232770093) (.fork (leaf 103915460059181) (leaf 95119232573485))) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))) (.fork (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 130303739076653))) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))))) (.fork (.fork (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 105015105872015))) (.fork (leaf 131404458746023) (.fork (leaf 105015105871919) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 97318524526761))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751783085) (.fork (leaf 132503030849709) (leaf 106114751766697))) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 1079557465668652625655670014004))) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 136901614280873) (leaf 136902151184553))) (.fork (leaf 138001528610971) (.fork (leaf 106115557187757) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139100905971885))) (.fork (leaf 139100905906333) (.fork (leaf 106115691405487) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 1104319288879598739917588643902) (.fork (leaf 1104319288916514748262704726078) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4522431)))) (.fork (.fork (leaf 106115691389089) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 125908377215173))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 1119166711812874212685653246020) (leaf 119311307448517)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4587973) (leaf 118211393167559))) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231))) (.fork (leaf 119311441666247) (.fork (leaf 4587975) (leaf 110514274869385)))) (.fork (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 114912455598217))) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)))))) (.fork (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (leaf 123709622460617) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4587977))) (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 4407755) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4538827) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 123710025113807) (.fork (leaf 132507191877839) (leaf 4407759))) (.fork (leaf 4506063) (.fork (leaf 123709085573321) (leaf 132505178595529))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506252353743) (leaf 132506252353741)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (.fork (leaf 120410953392339) (leaf 133605092925651))) (.fork (leaf 133605361361107) (.fork (leaf 1153833264669805403740172337234) (leaf 4440531))))) (.fork (.fork (.fork (leaf 134705007206597) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412))) (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 123709890961621) (.fork (leaf 136905641107669) (leaf 4440533))) (.fork (leaf 122609976631495) (.fork (leaf 122609976631447) (leaf 135804116164807)))))) (.fork (.fork (.fork (.fork (leaf 135804653068487) (.fork (leaf 135804653068375) (leaf 1163737994057491022556762914902))) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)))) (.fork (.fork (leaf 123710025179351) (.fork (leaf 136905775325399) (leaf 123709622509781))) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 123709622509769))))) (.fork (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136903762026697))) (.fork (leaf 136904298930377) (.fork (leaf 122610379350171) (leaf 121510733439131)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 123709890978005)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653)))) (.fork (.fork (leaf 141304224555229) (.fork (leaf 123710025195735) (leaf 123710025195727))) (.fork (leaf 123710025162959) (.fork (leaf 123710025162911) (leaf 123710025097375))))) (.fork (.fork (.fork (leaf 122610245099727) (.fork (leaf 1183547452574598831010953281630) (leaf 4489695))) (.fork (leaf 123710025179297) (.fork (leaf 123709890896033) (leaf 123709622460577)))) (.fork (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))))) (.fork (.fork (.fork (.fork (leaf 4424161) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 127008962797667)))) (.fork (.fork (leaf 129207986053219) (.fork (leaf 133606032564323) (leaf 129208120270947))) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 133606435217507))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4588003) (.fork (leaf 1198399711211152762293703704676) (leaf 4424165))) (.fork (leaf 4555237) (.fork (leaf 4588005) (leaf 135805726941411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 132506789388457) (leaf 136904835899561))) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 138004750229731))) (.fork (leaf 131407411962059) (.fork (leaf 132507057873069) (leaf 139104127639725)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 139104127590573))) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063)))))) (.fork (.fork (.fork (.fork (leaf 132507192058031) (.fork (leaf 132507191861423) (leaf 131407411798191))) (.fork (leaf 131407143362735) (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902751813742)))) (.fork (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 4456943) (leaf 4489711))) (.fork (leaf 4555247) (.fork (leaf 132507192107241) (leaf 141303419363565))))) (.fork (.fork (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 1228113899115946189564484649072))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228113899115955198964373258352)))) (.fork (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4530727) (leaf 4555249))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 135805995344051)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 139104933028083) (leaf 136905641320629))) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 136905640812661)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 1242968575345848894931856703606))) (.fork (leaf 1242968575382764907675556167798) (.fork (leaf 4456951) (leaf 4522487)))))) (.fork (.fork (.fork (.fork (leaf 4555255) (.fork (leaf 4588023) (leaf 1247920940039696207939779362936))) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4497955))) (.fork (leaf 4522489) (.fork (leaf 4588025) (leaf 139105067229403))))) (.fork (.fork (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163867))) (.fork (leaf 139105067163835) (.fork (leaf 139105067163771) (leaf 139105067032699)))) (.fork (.fork (leaf 139105066770555) (.fork (leaf 138005018534011) (leaf 138005018271867))) (.fork (leaf 138004481663099) (.fork (leaf 139105067245805) (leaf 139105067245789))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)) (.fork (leaf 4465183) (.fork (leaf 4522493) (leaf 4432411)))) (.fork (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224751809))) (.fork (leaf 141304224686305) (.fork (leaf 141304224686273) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303956250849) (.fork (leaf 141303956250817) (leaf 141303956119745))) (.fork (leaf 141303419248833) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (.fork (leaf 1171471) (leaf 1220629))) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))) (.fork (leaf 1400875) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (.fork (leaf 1597507) (leaf 1613893))) (.fork (leaf 1630279) (.fork (leaf 1663051) (leaf 1679437))))) (.fork (.fork (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911)))) (.fork (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1892455))) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 1990771)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929)))) (.fork (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 137998441078801))) (.fork (leaf 138003004481621) (.fork (leaf 138003138699351) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1204363) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 12885426187))) (.fork (leaf 12886040640) (.fork (leaf 548875) (leaf 1138755)))))) (.fork (.fork (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13825064971))) (.fork (leaf 14228217940) (.fork (leaf 14362435670) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 16644137080) (leaf 16912449547))) (.fork (leaf 16912572540) (.fork (leaf 10201751576) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (.fork (leaf 11678146606) (leaf 12080799796))) (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422977096) (leaf 13825630286))) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644202616) (.fork (leaf 16912638076) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 105563317338136) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 113259898847256))))) (.fork (.fork (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 131951596797976))) (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12214255651))) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 548899)))))) (.fork (.fork (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13825064995) (.fork (leaf 14227767331) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 116559910174766)))) (.fork (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 13087703092))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 117659824472116) (.fork (leaf 131953475846196) (leaf 136351522422836)))) (.fork (.fork (leaf 138550545711156) (.fork (leaf 105565330604086) (leaf 12214362166))) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 116560447045686))))) (.fork (.fork (.fork (leaf 117659958689846) (.fork (leaf 131953610063926) (leaf 136351656640566))) (.fork (leaf 138550679928886) (.fork (leaf 12885450816) (leaf 13087801408)))) (.fork (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336))) (.fork (leaf 117660629778496) (.fork (leaf 131954281152576) (leaf 136352327729216)))))) (.fork (.fork (.fork (.fork (leaf 138551351017536) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13825065027) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 16912449603))))) (.fork (.fork (.fork (leaf 16913031292) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (leaf 117661166649416) (.fork (leaf 131954818023496) (leaf 136352864600136)))) (.fork (.fork (leaf 138551887888456) (.fork (leaf 131955220676686) (leaf 136353267253326))) (.fork (leaf 138552290541646) (.fork (leaf 131955623329876) (leaf 136353669906516))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 131955757547606)) (.fork (leaf 136353804124246) (.fork (leaf 138552827412566) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2236427))) (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2531339))))) (.fork (.fork (.fork (leaf 2727947) (.fork (leaf 2728075) (leaf 3022859))) (.fork (leaf 3022987) (.fork (leaf 3088395) (leaf 3121291)))) (.fork (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3530891))) (.fork (leaf 3678219) (.fork (leaf 3678347) (leaf 3743883)))))) (.fork (.fork (.fork (.fork (leaf 3940491) (.fork (leaf 4071435) (leaf 4071563))) (.fork (leaf 4137099) (.fork (leaf 2236563) (leaf 2302099)))) (.fork (.fork (leaf 2482323) (.fork (leaf 2531475) (leaf 2547859))) (.fork (leaf 2728083) (.fork (leaf 2793619) (leaf 2810003))))) (.fork (.fork (.fork (leaf 3022995) (.fork (leaf 3088531) (leaf 3121299))) (.fork (leaf 3137683) (.fork (leaf 3481747) (leaf 3514515)))) (.fork (.fork (leaf 3530899) (.fork (leaf 3580051) (leaf 3678355))) (.fork (leaf 3743891) (.fork (leaf 3793043) (leaf 3842195)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3858579) (leaf 3940499)) (.fork (leaf 4071571) (.fork (leaf 4137107) (leaf 4169875)))) (.fork (.fork (leaf 18321965080) (.fork (leaf 20737884184) (leaf 22348496920))) (.fork (leaf 24764416024) (.fork (leaf 25301286936) (leaf 25569722392))))) (.fork (.fork (.fork (leaf 25703940120) (.fork (leaf 28522512408) (leaf 28925165592))) (.fork (leaf 30133125144) (.fork (leaf 30669996056) (leaf 31072649240)))) (.fork (.fork (leaf 32280608792) (.fork (leaf 33354350616) (leaf 33891221528))) (.fork (leaf 34159656984) (.fork (leaf 2236451) (leaf 2236579)))))) (.fork (.fork (.fork (.fork (leaf 2301987) (.fork (leaf 2465827) (leaf 2531363))) (.fork (leaf 2547747) (.fork (leaf 2727971) (leaf 3022883)))) (.fork (.fork (leaf 3023011) (.fork (leaf 3088419) (leaf 3481635))) (.fork (leaf 3481763) (.fork (leaf 3530915) (leaf 3678243))))) (.fork (.fork (.fork (leaf 3678371) (.fork (leaf 3743779) (leaf 3940387))) (.fork (leaf 3940515) (.fork (leaf 4071459) (leaf 4071587)))) (.fork (.fork (leaf 4136995) (.fork (leaf 4137123) (leaf 18322145326))) (.fork (leaf 20738064430) (.fork (leaf 20872282158) (leaf 22348677166))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24764596270) (.fork (leaf 25301467182) (leaf 25569902638))) (.fork (leaf 28522692654) (.fork (leaf 30133305390) (leaf 30670176302)))) (.fork (.fork (leaf 32280789038) (.fork (leaf 33354530862) (leaf 33891401774))) (.fork (leaf 34159837230) (.fork (leaf 18322194484) (leaf 20335460404))))) (.fork (.fork (.fork (leaf 20872331316) (.fork (leaf 23019814964) (leaf 24764645428))) (.fork (leaf 25301516340) (.fork (leaf 25569951796) (leaf 28522741812)))) (.fork (.fork (leaf 30133354548) (.fork (leaf 30670225460) (leaf 31072878644))) (.fork (leaf 32280838196) (.fork (leaf 33354580020) (leaf 33891450932)))))) (.fork (.fork (.fork (.fork (leaf 18322210870) (.fork (leaf 20738129974) (leaf 22348742710))) (.fork (leaf 23019831350) (.fork (leaf 24764661814) (leaf 25301532726)))) (.fork (.fork (leaf 28522758198) (.fork (leaf 30133370934) (leaf 30670241846))) (.fork (leaf 32280854582) (.fork (leaf 33354596406) (leaf 33891467318))))) (.fork (.fork (.fork (leaf 18322292800) (.fork (leaf 18859163712) (leaf 20872429632))) (.fork (leaf 22348824640) (.fork (leaf 23019913280) (leaf 24764743744)))) (.fork (.fork (leaf 25301614656) (.fork (leaf 28522840128) (leaf 28925493312))) (.fork (leaf 30133452864) (.fork (leaf 30670323776) (leaf 31072976960)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31475630144) (leaf 32280936512)) (.fork (leaf 33354678336) (.fork (leaf 33891549248) (leaf 34159984704)))) (.fork (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2302019))) (.fork (leaf 2531395) (.fork (leaf 2728003) (leaf 2728131))))) (.fork (.fork (.fork (leaf 2809923) (.fork (leaf 3022915) (leaf 3023043))) (.fork (leaf 3088451) (.fork (leaf 3481667) (leaf 3481795)))) (.fork (.fork (leaf 3530947) (.fork (leaf 3678275) (leaf 3678403))) (.fork (leaf 3743939) (.fork (leaf 3940419) (leaf 3940547)))))) (.fork (.fork (.fork (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4137027))) (.fork (leaf 4137155) (.fork (leaf 17517051976) (leaf 18322358344)))) (.fork (.fork (leaf 18859229256) (.fork (leaf 19127664712) (leaf 19261882440))) (.fork (leaf 20738277448) (.fork (leaf 20872495176) (leaf 22348890184))))) (.fork (.fork (.fork (leaf 22483107912) (.fork (leaf 24764809288) (leaf 25301680200))) (.fork (leaf 25570115656) (.fork (leaf 25704333384) (leaf 28522905672)))) (.fork (.fork (leaf 28925558856) (.fork (leaf 29328212040) (leaf 30133518408))) (.fork (leaf 32281002056) (.fork (leaf 33354743880) (leaf 33891614792))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34160050248) (leaf 18322407502)) (.fork (leaf 20335673422) (.fork (leaf 20738326606) (leaf 20872544334)))) (.fork (.fork (leaf 22348939342) (.fork (leaf 24764858446) (leaf 25301729358))) (.fork (leaf 28522954830) (.fork (leaf 30133567566) (leaf 30670438478))))) (.fork (.fork (.fork (leaf 33354793038) (.fork (leaf 33891663950) (leaf 18322456660))) (.fork (leaf 20872593492) (.fork (leaf 25570213972) (leaf 28523003988)))) (.fork (.fork (leaf 30133616724) (.fork (leaf 33354842196) (leaf 33891713108))) (.fork (leaf 18322473046) (.fork (leaf 24764923990) (leaf 28523020374)))))) (.fork (.fork (.fork (.fork (leaf 30133633110) (.fork (leaf 30670504022) (leaf 33354858582))) (.fork (leaf 33891729494) (.fork (leaf 17517379696) (leaf 18322686064)))) (.fork (.fork (leaf 18859556976) (.fork (leaf 19127992432) (leaf 20335951984))) (.fork (leaf 20738605168) (.fork (leaf 20872822896) (leaf 22349217904))))) (.fork (.fork (.fork (leaf 22483435632) (.fork (leaf 23020306544) (leaf 25302007920))) (.fork (leaf 25570443376) (.fork (leaf 25704661104) (leaf 26241532016)))) (.fork (.fork (leaf 28523233392) (.fork (leaf 29328539760) (leaf 30133846128))) (.fork (leaf 30670717040) (.fork (leaf 31073370224) (leaf 31476023408)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31610241136) (leaf 32281329776)) (.fork (leaf 32549765232) (.fork (leaf 33355071600) (leaf 33891942512)))) (.fork (.fork (leaf 34160377968) (.fork (leaf 17517445240) (leaf 18322751608))) (.fork (leaf 18859622520) (.fork (leaf 20738670712) (leaf 20872888440))))) (.fork (.fork (.fork (leaf 22349283448) (.fork (leaf 23020372088) (leaf 24765202552))) (.fork (leaf 25570508920) (.fork (leaf 28523298936) (leaf 28925952120)))) (.fork (.fork (leaf 30133911672) (.fork (leaf 30670782584) (leaf 31476088952))) (.fork (leaf 32281395320) (.fork (leaf 32549830776) (leaf 33355137144)))))) (.fork (.fork (.fork (.fork (leaf 34160443512) (.fork (leaf 18322784380) (leaf 18859655292))) (.fork (leaf 20336050300) (.fork (leaf 20738703484) (leaf 20872921212)))) (.fork (.fork (leaf 22349316220) (.fork (leaf 24765235324) (leaf 25302106236))) (.fork (leaf 28523331708) (.fork (leaf 28925984892) (leaf 30133944444))))) (.fork (.fork (.fork (leaf 30670815356) (.fork (leaf 31073468540) (leaf 31476121724))) (.fork (leaf 31610339452) (.fork (leaf 32281428092) (leaf 33355169916)))) (.fork (.fork (leaf 33892040828) (.fork (leaf 46574649350) (leaf 7586487))) (.fork (leaf 46708883464) (.fork (leaf 7881631) (leaf 7881401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46843117578) (.fork (leaf 8176315) (leaf 67116753595))) (.fork (leaf 46977351692) (.fork (leaf 8471527) (leaf 8487913)))) (.fork (.fork (leaf 69667201725) (.fork (leaf 8766475) (leaf 8782861))) (.fork (leaf 8799247) (.fork (leaf 9061423) (leaf 9077809))))) (.fork (.fork (.fork (leaf 9094195) (.fork (leaf 47380054034) (leaf 76781609667))) (.fork (leaf 76915843779) (.fork (leaf 77050077891) (leaf 9667705)))) (.fork (.fork (leaf 9684091) (.fork (leaf 9700477) (leaf 9962653))) (.fork (leaf 9979039) (.fork (leaf 9995425) (leaf 10257601)))))) (.fork (.fork (.fork (.fork (leaf 10273987) (.fork (leaf 10290373) (leaf 10552549))) (.fork (leaf 10568935) (.fork (leaf 10585321) (leaf 10847497)))) (.fork (.fork (leaf 10863883) (.fork (leaf 10880269) (leaf 48185458718))) (.fork (leaf 91413127887) (.fork (leaf 91547361999) (leaf 91681596111))))) (.fork (.fork (.fork (leaf 11453779) (.fork (leaf 11470165) (leaf 11486551))) (.fork (leaf 48453926946) (.fork (leaf 96379790035) (leaf 96514024147)))) (.fork (.fork (leaf 96648258259) (.fork (leaf 48588161060) (leaf 12060061))) (.fork (leaf 12076447) (.fork (leaf 99064472277) (leaf 99198706389))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48722395174) (leaf 12355009)) (.fork (leaf 12371395) (.fork (leaf 12387781) (leaf 12404167)))) (.fork (.fork (leaf 101749154519) (.fork (leaf 12649957) (leaf 12666343))) (.fork (leaf 12682729) (.fork (leaf 12699115) (leaf 12715501))))) (.fork (.fork (.fork (leaf 48990863402) (.fork (leaf 12961291) (leaf 106178880219))) (.fork (leaf 12977677) (.fork (leaf 12994063) (leaf 106715816667)))) (.fork (.fork (leaf 13256239) (.fork (leaf 13272625) (leaf 13289011))) (.fork (leaf 13321783) (.fork (leaf 13551187) (leaf 13567573)))))) (.fork (.fork (.fork (.fork (leaf 13583959) (.fork (leaf 13616731) (leaf 49393565744))) (.fork (leaf 113561756385) (.fork (leaf 113695990497) (leaf 113830224609)))) (.fork (.fork (leaf 13911679) (.fork (leaf 14157469) (leaf 14173855))) (.fork (leaf 14190241) (.fork (leaf 14206627) (leaf 14452417))))) (.fork (.fork (.fork (leaf 14468803) (.fork (leaf 14485189) (leaf 14501575))) (.fork (leaf 14747365) (.fork (leaf 14763751) (leaf 14780137)))) (.fork (.fork (leaf 14796523) (.fork (leaf 15042313) (leaf 15058699))) (.fork (leaf 15075085) (.fork (leaf 15091471) (leaf 50064736314))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125777060587) (leaf 125911294699)) (.fork (leaf 126045528811) (.fork (leaf 126179762923) (leaf 50198970428)))) (.fork (.fork (leaf 15648595) (.fork (leaf 15664981) (leaf 128327508717))) (.fork (leaf 15681367) (.fork (leaf 128730211053) (leaf 15943543))))) (.fork (.fork (.fork (leaf 15959929) (.fork (leaf 15976315) (leaf 16009087))) (.fork (leaf 16238491) (.fork (leaf 16254877) (leaf 16271263)))) (.fork (.fork (leaf 16304035) (.fork (leaf 50601672770) (leaf 135576150771))) (.fork (leaf 135710384883) (.fork (leaf 135844618995) (leaf 136113087219)))))) (.fork (.fork (.fork (.fork (leaf 50735906884) (.fork (leaf 16844773) (leaf 16861159))) (.fork (leaf 16877545) (.fork (leaf 138260833013) (leaf 16910317)))) (.fork (.fork (leaf 50870140998) (.fork (leaf 17139721) (leaf 140542812919))) (.fork (leaf 17172493) (.fork (leaf 140677047031) (leaf 17205265))))) (.fork (.fork (.fork (leaf 51004375112) (.fork (leaf 142959026937) (leaf 17467441))) (.fork (leaf 143093261049) (.fork (leaf 143227495161) (leaf 17500213)))) (.fork (.fork (leaf 17746003) (.fork (leaf 17762389) (leaf 17778775))) (.fork (leaf 17795161) (.fork (leaf 18040951) (leaf 18057337)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18073723) (leaf 18090109)) (.fork (leaf 18335899) (.fork (leaf 18352285) (leaf 18368671)))) (.fork (.fork (leaf 18385057) (.fork (leaf 18630847) (leaf 18647233))) (.fork (leaf 18663619) (.fork (leaf 18680005) (leaf 51675545682))))) (.fork (.fork (.fork (leaf 18942181) (.fork (leaf 155174331139) (leaf 18958567))) (.fork (leaf 155308565251) (.fork (leaf 18974953) (leaf 19237129)))) (.fork (.fork (leaf 19253515) (.fork (leaf 19269901) (leaf 19532077))) (.fork (leaf 19548463) (.fork (leaf 19564849) (leaf 52078248024)))))) (.fork (.fork (.fork (.fork (leaf 19827025) (.fork (leaf 19843411) (leaf 162557207305))) (.fork (leaf 162825675529) (.fork (leaf 52212482138) (leaf 20138359)))) (.fork (.fork (leaf 164973421323) (.fork (leaf 165107655435) (leaf 165376123659))) (.fork (leaf 52346716252) (.fork (leaf 20433307) (leaf 20449693))))) (.fork (.fork (.fork (leaf 167523869453) (.fork (leaf 167658103565) (leaf 167926571789))) (.fork (leaf 52480950366) (.fork (leaf 20744641) (leaf 169940083471)))) (.fork (.fork (leaf 20761027) (.fork (leaf 20793799) (leaf 21039589))) (.fork (leaf 21055975) (.fork (leaf 21088747) (leaf 21334537))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21350923) (.fork (leaf 21383695) (leaf 52883652708))) (.fork (leaf 177322959637) (.fork (leaf 177457193749) (leaf 21678643)))) (.fork (.fork (leaf 21940819) (.fork (leaf 21957205) (leaf 21973591))) (.fork (leaf 53152120936) (.fork (leaf 22235767) (leaf 22252153))))) (.fork (.fork (.fork (leaf 182289621785) (.fork (leaf 22268539) (leaf 53286355050))) (.fork (leaf 184705835803) (.fork (leaf 184840069915) (leaf 184974304027)))) (.fork (.fork (leaf 53420589164) (.fork (leaf 22842049) (leaf 187256283933))) (.fork (leaf 22874821) (.fork (leaf 187390518045) (leaf 53554823278)))))) (.fork (.fork (.fork (.fork (leaf 189672497951) (.fork (leaf 23169769) (leaf 189806732063))) (.fork (leaf 53689057392) (.fork (leaf 23464717) (leaf 192222946081)))) (.fork (.fork (leaf 192357180193) (.fork (leaf 53823291506) (leaf 194773394211))) (.fork (leaf 194907628323) (.fork (leaf 24070999) (leaf 24087385))))) (.fork (.fork (.fork (leaf 54091759734) (.fork (leaf 24365947) (leaf 24382333))) (.fork (leaf 199740056359) (.fork (leaf 54225993848) (leaf 24677281)))) (.fork (.fork (leaf 202156270377) (.fork (leaf 24972229) (leaf 25267177))) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [281815159004980933183323050757386932231,281815159094112616011870430550123876360,43893531317140859200334999466348554,29856974738307892275596510602104844,186104251986542214742887145169368649748,297767599082865471574570125482344321068,249914984625695158228834904699001540654,337644682622688423273183280481670402095,34387775710035903254576,337644439144631823594504201035474407474,329669314647975300667699457731209990196,20771693305280312827445610525757506,2559070961079120779234352167221199404470363,297767842154853557047076814216054706277,1911588589766211018007340781685,2535586541190792238241093783670,128285268900949185862468350971773489273,16957689073155710546281297900769438,186104251986542214890497141950568992992,186104251986539797038821883895200616686,43974660955555465882030788471492854,3451271432104923555540830720346301419610610716576761226216440254796030,769630769468,788958253373,798621995326,180786690887054981592196098807461843269,13063327776339870628582191630913865,22717804197570936019325552790081868,2795589178279578608743152335584827031729545696354209435984,43567507215594198805125342282715474,252573765135816230549585931142220648804,227315350220309965244915488546307740027,42512821916204311943080085215842735,68632568485847214890493107305896846078337318039702199427945683078695625839441310319402786452332974545,562238001036060384382919535054430422910812942130786892616136674626395369831758073821565114483710755967457,694494260031045305145744858446818013425355408697496054,93546453467526608187569197634639948362940459422206,2069084283911476922245239812763870050030079]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 322738194006841052299898783079338248175264596808264541553044768611504484499828750177217256573516144478110946199621981887086898388037402327614489904343345875495988680836493164728764774362323223852701704590446077892319687217639860425580090245825678539827535996567766163662153917018923134892837354008998931902215856891060191545748698138030133054574865802514388088427871272558287320369239518113214221264775509264661740859423495224735581116791496516717053085584663656203386426581094008442514284543502085784981264389797665345533952635781315583350078455688667434846276438334197215297617989870257517523951348498974545658379881701587293554144629150736842946988980242136830105117286198597095427229926870339410806144268563127615919461831037464048023107997144867768438184728301061928003719036337923782595817382397354794457183925383275536673777955272515253885067243885509858475517904950765158460458459066809810463079225504276228250688344614831846272311916459820186968088522982951336358552495311755490310314306211390637823243304520800446605359832177216789412010353592294881079498046635888131870520295752118717917617092329024515055757918474178071928510582139606372114686211863994123690617980947320300074193415854727699401131691482062911172013251278798185627565660275238887483930164023759883105827414647078831541857650824229500552339546936271830996054589888642922013662500317629369750294303869404815025300558231126214873052621748237480353737473597566394427033893150047014581764575324861908729384387037936017600458443140661972762565204779362295187360618636315290331500630423080833739736538867938049111077897375691943855991294154486368309256099493358554010148842846997316107896699111170741672192909320056969244795873315230571129914941009615752465119571930615263474145697312573583781127284452396796102889549621643598363182916570582898120162599663043178489645287359080125985848971053565358456222255345794443990033087776277018343014162381837601659789458326031044412493064141715508356731328663050824672741589772219974948021242894992903033039010480860901077438718662699175702479468443803854507767181416754371482728483501981032793432227434788308644356226771415145222676078729809279377195710940885312042917766435039923404085891640446252932627635964453251962026810479474689633095281075601801066007558600574297697341247760654830857868637090441601268335771378460265204512882627583738026102152585990872136020617961050424356951744622189684821543517976762020171387978199651930243388208624667164416068866142780256586392757372251513140081374786077157309375779234785740239659147841620725719515535449600834032584368637391227838300444977757021225154394015675361523750653276523507658036628065524701733859193698281457576775595336678653392689222494871375818314832274621665439667133956495894197821962175923943743552544596128220183687635346534578891587393059041750489387056729956274118041771623915069820545049541298052577895309873735357468014393338502747677361400400711678)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [30830520495764038548345119040770561,180786690887057399296261342489443832366,2341300876828104719811335405163223560131219,32886730854116157514563312765433374896712696566423,297767599241321796603098800669432222361,249914984625687904231195323970551976602,25151990491887668129870123727786652,329669314529127012267222960764056244893,206045106109574001498440149221755359902,40161567950068951842328705229722273,334986226631124635566015799560618381986,4660951431707867745108960403071523458006082614821713953097784756995080794653778693521862724989047142745215666,19148823191266106692505162491794213,69453588510943373620175882857872405211056676319624461802224155696479588044383802493447513771731948408,33207904665252160344988,568963797081648128136918795317527641927169353755509952463305544178947820638311410407095968516000607998975]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 11426930381664030737386498481727602537355676900469251294894753496410654609049482905699114297018416315875065866118792993906647486087474712352121476211644013554450996404724059062988248375592228185092664097862050638047284483298665463896304859697287480337758000140855753478648488794036096619980931297415928989495147617486792849965125776240329034747425783301166902907056538609089373312972665870449886920351746296219825050157932648627531331523726977336702859241543490823728789610917351250826984441021421654669807367313651359979357398228148061353149716076770280789255117147039384181777639104571933703509974630307737090713802970347945689687125647352368225322047521360719518331920987019164012027496786665140499244273107650652211982543593770434344174638275510560504014171533172668938474562739370529862323277966055521095632552064331812830713379541312516449537031412720927117377321242695665553258339771715846819765419196876102208943469227441479143327643740545210154752818693775906515212028241552438223394531997466871490397367846711419408979388615758813729327721807835522547980432064217313953650967505775068995779896487337139267724963710539316107605891543758551013729146158534894734670810244947239326301772992075107255393864800131754333200283877383670482054560465498727847938327002553151033710101872667411854817070855100946076156112627875815109062839701344128548787502368071475688001516926600553235488021632134948551340891172116100445323356446236025143923615827040028176704770225149875700276427062903230206911511951584963505266184051692163831746749119672492066581214872799369203399372120348496195796697009300282632668632283727283897410652417780988088674680352490902157319492018437235777285926116513630216530328146021889231739451056874277546903981505428909180242983816492548021991740947036932002309916920249098079088563677610206290553995270812220271161443977372675306507686611254540540313120451477872549746034657184223626782439508500914176490223755486562946041927273654052699924204996812421343695713394196035650383056803240636748930808827670293107083463498431154342817239854986484102395860822605023208674224792560621760328061345870848952326833381549327895369078025609580091200713923331618442274883697771292274318562694930312867982791235697301857767256157758264012485766396485014078919326592451232273602331307835061771324049490730279170510714747182366733165899825562696742740537765212052678365023761064305759765139867958398489553636089136299409402966913580974661034592996847617641076933112982093030587344716766215912895434319690436460006164522893708737290057821131944307438724964838299085412441238534254261171350452265405315487363769745473275027836686047251561537094031184562973828405567286306039234527306080207608198412432781262571043385852020143793841499963992233928302253033900091029746381717737022232990039884744857968017921810460639239184)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [22717804196366732980586534314742800,22068687851214777970012097658524771,40891873363221060489675871935042661,204715716399240931661029344854877541479,13738239170499473369203402596375472641592136808,43567269502090665129625028923593834,206045106198743160584691743550461383790,4753999269073820604872522732655,22717804196366732980586532435137649,281811994949073091083036218040371123314,34400878286054996355003299541554293,334986226631124635566015735788138665078,140940973175,145237709944,281815159004971260743622292214492959869,3644650234838908665822849799294,41216362200273177183272971102196865,337644682622678749505226878858565653635,24989711405599679413259709092336773,310727143257405572244051082,29856974738307892383682901658997899,54459418700839577851021,146314007696,139865003153,149533529234,133428188308,272040336582231908244264085,146312696984,334985983202574757716887362800646362265,159520016827088088620920342422063813786,223676219365146526047016092,3644632100508856551023087981725,3288099320137791868688260273310,3288099321908733349556975441055,1484759985806680735895459857299617038740705919328588961,310722420152270789985178787,3268289863133344097525284803750,34388352219162156209320,37929982867170267763885,1393956765137815488747451103605635253277872,26936109646286007343011323707790518,220668399459944399538034935507264640185,43162096766047774152942870219265210,186104251986539797038821883895201076411,751328401830199965595201289394025873053751355124290748,220668398865760987745790957904384791742,43242750948432238402841872903017664,563780949186,40242836255903469238386607995000004,29858083935000943687662457752917190,41216362200273177273388948142855369,281816538773338266188432059822844941514,2876421133925833994047036988981951233429778507178304072823444661708402899029643973594951292108,60728577971625924801637572095438055557830076610872106939645001719716043731941977892278805310030497011449345447118,573829897749107476168186250183654511214324864323082403391204705217625217899200285308694874684258216390417087293658320,285803329829594543882776625237187826897,4575694797429831507103958144216,20991059122413396394880622495019825286876602787495307253255376599743928248554658382988984045128159956334869092787125124961499,4912455596463784758257670165725,2911758289621937579575088452830,36348583891762914624395108503524575,297766625527204496884829701561064101088,20991059103942353009541002968948684076640424305316057674147375353168287920406441146319646644457451857450289950517214343959778,180786691213871151963536491380830639331,149533594852,34887794776707811614253449079100646,904032306555553959086944797447808493758212629883983081,4536095224758220198756466627818,6780210604102225112707166389909115995549111531,42594189297145527381072347183256813,1408686131861999970442133991253631327601768522752655254096239823138288611831129731651747022023442090089997550471157036052948178801902,4575714140242945341170752361711,249914984625687903935524994637622908145,4912455596463820795857493038322,244587769029903480873579303445681706229,329669314529129430118844100839923422455,18256317950211226073081385088455929,10348640242513888695765120031128780664122119419,29856974723800339286011030179058940,244588337076025290608459886472533021949,1377612573726014577452667119676556716020992,83725506942147299769180255957277744220964241320049792995226109978623667905052937523845661599190224822819109311745,329669314529127012267078770800868201730,11688601005774100301415886826522502505215211105205539712778138880067362179983908353878600932871552231744774735344893450735822864394716370491041486087,44542568424457712653901311507502345,200727545010123037155373195676716569866,206045106198739534249954757431967028492,41945152189828673927506035142104335,372204367044940739490769006057225262354,220668399459952862018772237907192354068,909405818912699452859273882662080536764318834103558795099174050632916096773138289080204883906842358551829,1408687486448392713068984534490515014759569891421060681697388272601024470626738814963516555117321840483860953292677799871237161325846,999813279286761791826310117152228161210990778504025369,2693952182760441666778899551516,30506011848044368562085525836174621,82523053139767097156500841891721603662947891855008733221423977001199176884194258000792247712017223246866758604063,170155869668251019964563625116552664353,30830530399284353119650679734310179,2562385144524212973544580221246659489316452256002836186443013230036712287992417366780283444734117875436023280403281450278,30506011848043777671793419247850791,2373977959347879584934389398718513078211882,220046932698750865074033963,20991059107636591832339501847304657818755474896704444888396093752288842463213291270819383290011633160218833379737208948364591,5031294213457524220588436395312,220668398984582678007402633110841857331,26936099741556029352577140663915831,24503517952928574582014416839185722,380176407275923842260080016913644009504578146004178235,180786690887057403723516010550748517692,81921826238576995850258914575646939630273213409141219080824812671451006071693076714741088220681458740389184902462,206045106109543777467506061348937241920,34401264537855543892709526683784515,434379265353,2115496342394193,2515960458220885,297460471126,297997407575,2599543206155608,2603941789537625,326455039322,346857444699,355448427868,355985364317,3074590211806558,3078988795188575,3237337797072224,3241736380454241,26592333226215839074,3329708048160099,27312997128062276964,415049553253,415586489702,3558424720545127,3576019054073192,444579878249,445116814698,3721181969552747,455856723308,3804755053811053,3809153637193070,473575626095,484314355056,484851291505,492905338226,493442274675,4134648807789940,4200627558520181,34447569756932642166,4205026141902199,4297396392990072,532101698937,532638635386,533175571835,4460143978321276,4521724145669501,4526122729051518,4530521312433536,572371932547,591164708230,591701644679,592238581128,592775517577,610494420362,611031356811,611568293260,612105229709,630361068942,630898005392,631434941842,649690781075,650227717525,669557429655,699087754652,699624691102,700698563999,720029455778,759225816487,798422177196,42350324925871564904188193846433198,42674843479529991630971349867009455,42837340469862738669863241236420019,5209379840009877354567828837812,5268800961895575607762986800565,43486615319706200879726026239841718,83875813667444825095765182715472261790716285003179925466951376600801729282660272464227338335086850019813153150393,82372746414469571830013694850230492339529344458531616496000612537985190204515081535886118428371334331371316417978,82973973315659673136353401883008562618537519191052146382901679026697435714944421297412825371957835119347491771835,83875813667444825095862962432175668037049781289832941213253278759765803980588430939702885787337586301311754802620,83274586766254723789523255399397597758041606557312411326352212271053558470159091178176178843751085513335579448765,44623698062872319335597100512646590,45434994447018386152554990564087231,6542160761198016,6383830549861825,52284005576271795652,417491071888430053463493,3508719924445637115697960390,50950777357238408647,50914823327547069897,3419248493249596529510323658,2115496879330763,38411225464251291084,42302810534544217550,42338843729609692623,49581595109050619345,49617549139278894546,49653582334344369619,3329777062053555943322686932,138791065045,138791327190,138790802903,138791982552,138792113625,138793686490,41944676733798531495709248820712923,41944914447302065171209562179835356,139867362781,139863430622,139865789919,42269195287456958222492404841289184,145237448161,145238234594,145238627811,145238758884,81320599337386894543821427826165463104931542389967673447621844023774685863335578477738833824844221670914407896549,81320599337386894543919207542868869351265038676620689193923746182738760561263736953214381277094957952413009548774,146312631783,81921826238576995850161134858943533383939717122488203334522910512486931373764918239265540768430722458890583250408,44218049870799285927118155486926313,2273827090666986,18665034552262858219,1255007116998648201488963053,304038102576089905894894,38375192269722752495,38447258659853702640,2577733410642181492685608433,43636038753577604594,43708105143708554739,44969266971537118708,3017836126260981110517077496,3020254273048115548219315705,3025090566622384423623792122,46914980341309445627,48248287725180032508,48284320920245507581,140937827838,140939335167]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 49851299941463504375673920607157757110528450401327904482646324909173842766747037938017818122020093874958884803361628660517473180377382741483481112706298985909313247209184327625090378033216558361724716351005599845464172534831304939821239014156409898925925615454533122788387507369208214170509201905917916318367481314432324918027920233077068369912150166555296409477021901969443784617190953521859761039668921027439302152408903655025931852061031514614494316156977240279359507591191565910860082560994421537561949737379171745653397695165314668202632783196855255160244385007902539266844686009982445106416294720128490795106132481457715923994626527126759526143954560880497201431873102163112944491657701595216549694469589305695387597870529380075748605841108722065220307385271731314969856828894859858941127244041889059042089548343732020453308447130016068957608371370267709707004942240134861855464186756789210918222809264141721788969454845986934320201286333760069753545389063159494724115079226280791260481850981602609852830647203302891256224284967236408667188499773718580567123967548241439775961942517156835768064901063961330530757908211039714992723992897064551739146826163142262640680493000246749393465002720469964987838876099421153749091512166243033176647274136961390565972865539226848200780477087556928557153481496269297827335539836261296013956467363084139822591305496847684390300920509354046609846149038472742389483615721298377473832003172627425557363629168427753390411266529123596350356925316684687261333830233165924687372439745938816226941974625289712696086903688776929322583701377271864629648564418940411088730838257413921684755479185020920276618713276933399995849352301521963713972373841961141990277143253026752872588710143588506309538451634457966634791253762847505024484747226124642069802190613150626353562812105708462570821717284647000451392319078921591797498753719644183608937323786273034381625201172776308935930083723225031672530951167523859135311777704858970293562063753749999943604182580736382463130023395446739823626833972952438607650367010114269725356441069082776223763100352678602399853052257256560722543051314003982752017000965007284023728973431941253818521737240306690461236848954989228866586753498890464971397231483356973065233600223538831146678839833371438215916849028569240406502867651432848001489855267902319716440465335625654588932629837947136235732731759847006974579608467814412208664201958306187683093684555556071671141798932835193946869749336528484689184919002692477415958729370792892268405062924347168621332230573187377767967201119802025582755197614166545029472654562400947408790334414806394457366539471915750975154053574100973364785365432005124294494343823350411407089442867741434973941399422414694349374494735349143181973340180223362522573822372064111941682722742768287673065564385905199376770307421658460482600425208122185456636537722930493267341889870633039207593251996221400833174277040102159397784631479887434425750911209129368938606507785450811426833539591924594157693294761752805432651199750047569365698886924612067696223735783767865347904645317116624877564506737260509738134585038671058584492790227924992224788057091340649043838100253299308924277199084031112350258237214354900289176372725224767418899653590453490969623648536227426632573283049062898323636614284182089354492346901020771270569244501476282439196928545095061412420810984091721431322845292219916769318014023891324760778285084680224453781405379167642664246812263171412811337625088313934299651617188644260469801316432920755462577647213141657786977656696917409285534138348530776912902429317629800111771395156202214414552920176497303434968582912744791668681156982853683914680393569189581391262621991779894012477695530810593607017135257295893712806615304026408831733573898401885877321383018016135171302186532783703544793448514745612381804713136224054964654545120692376472472311394053610882185923983204211839774657084249941324296607371924690102212205054460815111543947936452085595327667779802433918009711220828360099481202567331098757516186528325099871876547906926735896355444077426035088285857213244575695603617676926194)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [42593713841115384949275560861865472,142013011458,142013208067,142014453252,42918232394773811676058716882441733,5239090400952726481165407819270,143085311495,143085049352,143086753290,143086949899,143087015436,143087539725,144158922254,144159512079,147384997392,147386045969,148458673682,148461098515,148458739220,148459787797,148459984406,44867086978116139380684467528078871,149534316056,83725506942147299769278035673981150467297737606702808741528012137587742602981095999321209051440961104317710964249,150606222874,84326733843337401075519962990055814499972416052570322882127176467335913415482277285372368542776725610795284665883,84326733843337401075617742706759220746305912339223338628429078626299988113410435760847915995027461892293886318108,38184985057892621648649824672032699370586744981835378752929110764899561184123223751186710930757149,39453528841795159514012636540032755526599936409306903893650260868330508594737844051595359812687390,39520286584811593292031826042133307667693915131504123956456108463136750378693688122130402111493663,27276968179891574304,1832944199592210355155244579,36537499319772714532,37041964050689365541,37077997245754840614,37114030440820315687,2490680126233275344200209960,41864200768830801872999792976762409,42269848960903835281478738002482730,42918886068220688735045050043635243,43243404621879115461828206064211500,132933509403897990269499990891456271917,164834981778104946304777385899448243758,159518069715737120298897820064782915119,41864438482336106327835994766054960,42513475589652959781402306807207473,42837994143311386508185462827783730,132935456713295186360791064649102923315,132935618992379056497868450203435472436,41863963074673623860926996015355445,43162037289307330768059620097660470,8762595218031459531729811590747703,44136484395272087592125245222491704,159523424806761728873311335728447428153,43812421488185027889804267282896442,45435014256477161523720047385777723,45110495702818734796936891365201468,164844069446614031029320726785882723901,162185288936490540856786329507153974846,24610590908272809535,25187042864483210816,25223076059548685889,25943819126769260098,26520271082979661379,26556304278045136452,1784581263813488405508068933,29150615160069887558,29294747940331787847,30483922543940474440,31168553250184500809,31204586445249975882,33835088852551538251,33871042882779813452,34411540808761939533,34447574003827414606,35204271100739327568,2311737263841194171824936529,40242836246231619887554211526121042,7413156490676992773637398937431403266336679273788098991655883998988774869621823473178565101322077756402538067,70047594940076596211936798118121888565110888393023507781849774121116754696270239231310424210190243941433009608276,5031294213900534324130001360469,26936753365434291260024493385881174,37159692081219339868212979138926167,26936753373896771997326893313594968,4417277155666058993050818909786,3723878398533872701730916669020,3723878398533908756916214699613,3723869935610413541557664487006,3763492480381300689683561191007,4417277155518394959670354581089,2674044787859293618926168249954,4753999269073784576075503769188,4912455596463784758257938601573,3941850147122770305940413683302,3307889435804919377075756275303,3307908780684086572792720856680,3347527696463977645776763950697,2733473164185317259833700914794,4991683760158784831759117457003,4991683760158820860556136420972,216680227991626146631373964474400740973,3347527697054273456135469602414,41216362200272439403626001102968431,5031297842006212819711761978992,3565412399737351657696087250546,4575694797429831507103957063283,4575714142308998702820923479668,3288099321908733349558586054262,3288099321908679299764377228919,3684259481425906158219733636728,4753999269073820613670764811897,4753999269073820613670763239034,4575714142308998702820921644667,4575714142308998702819847902844,4753999269073820613668615755389,4912455596463820795851050587774,4892646137688395506226247964287,4971874301531059630702224676480,4971874301383395579727426819714,3446574990340905884941785372291,4892646137836059539611008308868,4892646137836059539611007260293,4734189810298395324043813131910,3307908780684086572791647114887,3307908780684086572792722691720,3644649025913053013600563107467,26936159182022499016046890506032780,281816538773338265745710202053815703181,29856974740725743464459209144702606,40242836246231324739633639013783183,41216391921713714539212265485670032,26936278003712760627722096963098257,30506011848043778176238358955202194,40891843652658051479112226904381075,40891873368057206489992155247580821,181245115454917082018488752111769658049384592709272,30506011848043777960030392737830553,30506011848043778176203183173146267,1225160758461483943025321675605075791976098,29856964820279139505146324918507172,38944454997077481061004461380474533,38944771949623418457329287430149798,2308633109533045621389528261846635585476263,2896563935180329289225474785376220488996520,22068687928581750510445708561356462,26936753373896771997313699174061744,1263261749083912920786357703147558789715634,29856974740727514964384231824332469,81320599337386894543849952298259388102625490464554037447683731988031701965927922034819886583258185080235851093690,171958756179495755854159912002301772663475547543595747709263724604599175443532859607339408280831289625696097663259424927363733180,366249468343028108293305653520233685140259164849361764491907299909017372558724669695804544853877354992227156075900709566435923648,674797538627334732431472216736068317476021348916393918477913240574343223515482460155955043166323766004054784955487938,91714892801540740355956259979051239932860737853126,20852803128183545181594074632427208,303081428020921273522829946884962129609,36997413005813602061590891610773195,37484250257423127868046414793086668,372203474579307724337596985681841821390,3479275619725248328983523385117586881175983825,38944762012251852933385782236813010,3114405128403832712753000328021233302698056496500839651027,253903155390880393487528392234463106772,18912333322331181515754800965945748105815398102,41216362199064251453774318968149723,3111260340189687441870816939491420278589857534313167217884632437435520578445531922578681106806384962531013610961502406778783308814046,2439314166664642563154065291558443775170271,1377619888455541752046503282937878840874724,2874788520043643710325391624171279861749477,297767842154864438117377160821046515431,82372746418955623133321765683315617287399772436307201874351828126251167886615851347979366215744463759549732591336,40242836246231324721562065900443371,11196286368021406582893516585490863704251307759,1937304864022783765156811261900865477808467485381319825136,676028851320972059906288569252376810787977952703243047957145121432537808927520905381596949797757389837184109744592633,82372746418955623667326692203054695812179316821356545763684928506778905214939778043426814019324038100916633704187,37159692087263968966286125012457212,38944762046103104012139907586725629,37484091789007808107531414598555391,1677031144686099795064038543006562897467137,3288235946907562943266064570114,3644650234838800511252675729161,827662429935830627035611691138165166577418,40891873363221060489695665292318475,312791155337428341223734799691519939017293987341294162850650799632261480335324335457973820296885847897747494925342518,2548198542959277460316934557748587632662327,2562385144975169901408630596594806862641049181726616807665538788121196589747716219582444249268998188503077380874869774136,20991059105173966445105168317603617344579974504220359316721682420026676629263164966281043212536378006509796451022464041981759,372204367015233805325378681560091400006,38944762046106646003185838929745739,40891873368057206742228927343400811,10544838505996790878585371873455051089480949450164382472044,8141604095638547892120304075643675190909192072249525737337,101027169409789287469257161853563410302,101027169409789287469365254841690068863,40891873368057206489985562741315498,26286993318060046824709804441835435,204715715834672574343773432228915320748,41216362206317068501699146976499629,4448773002337583486974940586348859744399432603767845665207629304600501,36997412994932236559161740448995254,8141586134879372922817173994998779313848241154857617168315,174443973988401363246565036099699655027577094983116954663274223548,36997412994932088985341109347817408,3288099320875715681430851164097,43486476661956663344217073532377026,34238985495089327422093531833014211,285803329859305104825625751834766809028,20991059107636591832384303304734843749885574784799381117405155969641606505725077060705043112224824135605491256625933326587846,101248867491562818833801255342198914292288746921722165474498504,41964343434077515671583358318487119015909215471751606002810431728223852489,372203474559489802933572223882201470923,281815159173344405303593612030386640844,20991059128571162261818950501245759640034962161998980210455812420634453900207935149242893824919286117780155168130475732604878,303082807254484882779267842521732224976,29856974740725743986881163159967699,40891873368057206490011954241607637,7405832655303098032860191661111268814701209764465127921622,353595011675925481313622101479824365527,2373973971095984761285114265297955621312472,69453588563907305594014232899865374793655494997978546660814271774265891959528215556335824762614945753,676028851320972059906288569252376810787977952703243036438412230328919870787185213550838597568556365528772442511742938,40891873363221060201412510434498523,3044700021254004619758104996994138252679977007639782983467474381678526202108839201741869992358526657606415815283374512448835709671388,204326360589841833817961397481073646494980847986698302172799043040354059427024856506541980776390521729770414306641781292089975028874171488222,5031297842006068598942917892063,69453588563907305594014232899865374793655494997978540814807722450654219144788884691203746138884773860,37484250253796350409202527539337189,171958756330810543266843707007504361419920882183386043672004204866845044456415902546638289079760003376048365461822000925321041895,3723878398533350242383841368041,38182514108393149888352743546556830650532699245298377981203883603912139340988103090196809509969014202240992385015,8807885858404403584494728145515170730052170966752867136944811538198864800487509934511566127055400089525426175]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 50470763590320385852503110259205052231620459546749911502948841157884016498703228251113160640960873074457653650498148385057041751908307482858340244976684756196231738642662571953398331341741243500428230875968941893204457211524988589405290771867281115301170579860431743322327562986488671781563314037583004342435068806825847881728786854902763959239850003004562773260863292594481526562981034822488801674782989129908348028834895122908574723892533509631683488161216756755513227140232886233972846038453932899689306075908255524864191732305216189231026193224813014909351058350854172834068901659870980827614172584136740112837304087954369207598371256185993194556557312751860263280607772896946393554488480205660922383187809018914393378819846331440880207948204409169812276771951621825524179912541794328239100907417490268399384944509712288207469480178280143645071005214423819733468931735235607497026028491874863877538180631359382649716782902803149053924755913868203499063858441694673548854388031992831315875937514252420589738881450308198149556189956077021871685262824353121190587592113963807049846132941558482456454255334539511890654730065948379996470929828342476127620910422436091118017666968426244318434823018374019681864090389524278846631591891602804930356645137756473061523575687488298829214254285051261236007802473326232635788229547126987075080051865847082002013956968369534497834277744194350809236679323812795939122635013663850399717635360182483893954814454780173235883226315935603141636634695392016832396586432215156820194421678439072892154332617044774779827110183658651470350844645301096327815767890865025174355405365873711156134877401040833278104034818404025692164260500555194258885298311993431057833202224103667190450479038070108877128374246591546338239948139637305104390248709559241815684496746482225529889859968341624547735446382555746175057389897000785841901064378452206701271569636233962892030473360248177404747938408312463001362009058987238302021008996230983122717840079851110460424459258982427610949015825930966525549370208548317030567268252688432864416700284453515102950674286663607487830805738282506271051358335823167873570805192673337491946699798353064287683011067861124558537460268279336879899896748704959828431099353960826985166021959126791846873867816713636352610467248246717131496311069513221813689509139651394190581814345705495567324044255992626706857100959580919722304275162497350764568926032725563974904156774576846070634477206496941889706515220892677356357317938690943310956032307722107040651392258082850782869518178279471920983179594587439538453610515246225927634161103995516184329496462738568376637303437932315529026569905015944848666935826069629284698876736845735417435936657639455595675911844243226608125618277775355580144756477029648181279606546917508077380329870967446322979534851191903049687781047891052030535527911523080609625639401214662704317810605591290629166388753410972503193056796026564221901489653268476401057949134299413630359721133168769641267816672017099233279166069393881025507565115275699370007720362551313923547256696469432294831116200268326046272951640918437167581647321364384215969714132866234171867980340706313223198941977766761166456334177922805738148713150226949988691892319756159114396516713582690697680275277801943131046609473989947920680190477040916679909985406305145594417234091570641331940261981559002196594557255477754557166453114740000143068131936528807979228653065875110422803389779019120136974210510379800118755674128879371375167400400586507068121771462549207351848826883435971571393509980613480941815861233327500353753382534201214712627589374648906695358097553744110450205590278330970499439972901943007012442189043431227360711442210987286322744853054895432048356661241613139850279888777961323792565992931840933471335154640471846767060182548566592162964989195826886453393728292151859599074950467864963297992559254423650644285114)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [41216391921713714629284258033080343,1677031148742631301095789977472634523883580,1034939117892732813243817557272740045661268557841096091355932426375198833152472337634258163845,297767842709465202494686367860962367624,22068687851214777970012093631699081,3049094187148236516265884678856758157973642,253903155380974455616898176337311635595,30830520495764334128664042811562124,40242836260739172444787531461335183,96914872464,11330096293040006539402480719477573655202961553,38944762012252443247225932884711570,11683460271360928952060639893887128,236968727547448260767086522290024252662352056466834517009813837981,343615741612568149783125404800753408159,180786690877151461277913056608269047969,269408099157023010857464874322448136472502234062624934,337644682622696886934710375181049501863,3644641772358171363418626857129,312388539099351519781270118753117083818,121319087369427989526499044688662689905019254315182,1390248186638632103560067205748182922421740641492620387420782619721060408452298496200434757788301971055998590521438085144351119818839616326310069,297767599320549959117363138262976174263,200727545634048443732645679314963470524,353584951521513355536728045205090015422,993845963730354090201080174089524756296421469681981631,40729594281769365617581106336045248,157129178440825475785569305188822543174088672090314,22068687852419423748623281525496012,281816538773349146078086733716388059341,27098557110553816461373319265327311,42090544034732784305106650597812284675208838649578493808331660898173036896770113972186817982040426134792369707217,42090544034732784305106650597812284675208838649578489388982296023687322785641613686723347525978379323314685450459,2308629782974481707271758689410057663420638,1708154090536852597520946979571300300130610831581067578884477444346933804677876088636582066306042102360099833765308633533945229711584,3723877189608053087101741963490,36348544277681657600330298464147687,29856964832369726425382651124259049,3723869935610413561348873787627,329669314529122173022133540928552868082,344805736732530969027433681697278236059310806217347021277853015117690825966800581327417193115876158150560211332602100,353584464694173729691511836379152718070,353584464743682867896637870471059151096,281816538377193826839723596556755278075,30506011848043778176200975827376380,206045106139284562441307294615890336002,206045106198746787804854419809362548996,40242836246231619959664587495086341,269408099157033899893044085076450046244453651451058439,42090544034732784305106650597812284675208838649578489388982296023687322780197095815988332110269237699227041241354,1502723302341950000475438147745099728807613035531868428,34400878286054996354937320522389773,350936555684355638941192705867319154959,40891873368057206742228926537701650,344805736732530969027433681697278236059310806217346985074543214264248856988540024214115185248464408982209939430807832,5138005863614841834119464184303257406641703936716124192991002932579018894731642295736550766538417740965845275,36348613544294975356118543554844958,180789044280397931634582743388680100128,249905248999747460172139049569671026977,22717804256813466701143979221195043,30830520495764333570149508827224361,2308629782568744379888528384419723834825002,20991079307323585645392306662954516002637818511558507082185291040879006131400722428062447816257110200375168409921533029488939,206045106079863439670147300489048037676,34401432877147376757435356195068206,138078680223181404993361107762814778457564928741192744262036322262957698760161042912745837008307460403,41468604950067456088376,2693930422095688636439908981055,117846611018938544692774650839391029344856662925787850137632522521847250051784196409739692274601793859,36348583901434320983144962203851077,42090544034732784305106650597812284675208838649578489388957800042103528495570887281859221189169756716790911703366,337644682622688420911333418336500750663,344805736732530969027433681697278236059310806217347021277853039661566549880953970091694409029066503878581320593545546,204715715834672573900997489475398572365,30506011848043777960030392468412750,28315135193648142646317009315633488,38944762012252738467188707616102737,9220415131473279904743260844288931987710562971142018701651,40242836246231324739686423089125717,22068687851210498055109441380161879,3723877190198438969444136556888,303082807254490927555939795688977865050,1484768762309598666152902183735459308652859624858589534,285803330275256584802972368088396667231,37971087502988172222155268792424802,26449272401929003310474641363016035,297767842154864438560044946779058641255,904032306555553959086944965825788019138168620870834536,1125539687318410392694197916050693039822638967943764333,312386348539688366926299757026638240111,12162788638775231605693017679464874624677701253279339714928,40891873363218994328232227413596537,38944762031595994230822947792099707,281812643986184034713948628240204831100,38944762012252295673268945161787776,40891804034950016888066559675472257,303082807343626238195071916825347627395,227315350190566762419493051415436925317,4912455596463658604682418624902,329669314529129429085700331937922980232,20991059122413396394880622495019825286876602787498021903382929996485358904771849619269679497110941376228745083498072243280267,4912451970867007552095396338061,4753995645838190659735691205006,281815159173344404860799685675424422287,44326257415633640977420624881014799925550000306806592688836952080736744761700129359682066807101841,4753999269073820598275452967315,204715716399240931513455381269547981207,42269383506330724808859309045881240,679722789401884042333007096748586269201656316325202099311406777249873938736919611482381826448184380459155613454277022,22068687892318255800852101250423199,467725722168228990297598725430587847305389067205243323373714318620871252580771,54455112777958980426148,8550731804208568873527441176528550850233262743289002414776583755019135091436074970510327709236506698308491685,37159692092102476167878035281910182,21905774902143333542426947486849447,23853123972656866553195402505591208,3288105366537777359709937375658,3644649025912980896623501023659,3644649027684030461684249827758,36347989618887069755918813199604144,36348613544293647046421249882331569,4912451969686361943163406817714,3644632100508784434046025898419,42090544034732784305106650597812284675208838649578489388982296023687322785641613686723347525978415354313143589300,42090544034732784305106650597812284675208838649578489388982296023687322785641613686723347525683231418135332624821,42090544034732784305106650597812284675208838649578489388712561839794799931646659580673309035413126366690032064950,42090544034732784305106650597812284675208838649578489388982296023687322769308060074518301279736398166589811300791,42090544034732784305106650597812284675208838649578489388957800042103528495570887281859221188431724822054505126328,5239044458524485725745940961722,5110298694438806177156432042427,5387754442782237254898101230012,5348195982444461412329622477245,5546266388730122256313482353086,5506652307472990087516710377919,5229169955971864506967905409472,5189555874714732338171133434305,5110327712200468000577589483970,5159816296010221388152397011395,5278658539781617894542712936900,4991680133381109799695511460294,2693952182761000181303219722695,29856974740725743968868964479965640,29856964829951874786153388479781321,4912447133983047440458673822154,3723877190198438934259764468171,34400957528725801118401359754041804,3723869935315211555790528485837,20121338831472439782021949282228686,16226640818596233474598515771611599,19472222495993072064118043697125840,20122567071119876834633877781486033,19798008903380192975681924988672466,19473074317231656356605387662170579,16226838893841764404973337294805460,19472222525010833725941464854567381,16226858700882688118967313617066454,2562385144975169901414099524503759137761961760736390867859613872591780803754729438339890693891578501263098419069004650967,312791155392476794605545727123389509599737448168201349481073524632575088437569965930574751751148479999861028162738648,2562385144674556450818501991894966851958055476486021995705869542804802059069437434626023518636641229644971611744362404313,30505982130228099313362727255841242,204715715923878000761675388690687990235,20991059122413396394878382203064497243641957245867169334205855702906779626254440798909732644523233565558716061255310627674589,1341088528850547207576482719795803471126791082954987998,204621648525601571337586618223614160771671452457439,45615444409196696627545047985152428444725024175308420929460544232871586330008820904716551691975220295262568353759208310675936,44708187053592298375647662783231651018097981860922717264789966849212277298943142023850158018634646824298867022422297039444449,1287211731689061386545984753071077159515751818330380770,993848156205877428237179536917616913653569662451259875,2562385147530659455788446106109101518558955342040891044606904128640326316631067790030653411069477989878563790829129931237,45367528243376085886427193609243599768169766739834019842950793558584310068775897274259026130285534502005394109152510135605734,32887310717063413337113088666322112093838343510504,122047519106602082881585457265569086092315010898409,904032306555553959089378864881746533872071292051986922,55635704398676391729645,330041766593454182076881390,27422946905149235695150390766049775,27422946905149825990960749471701488,37159692092101738298115086899845617,26773830569670458164952863059581426,8762981469831269181649889574099443,43162017529416284924488251405867508,42918628614172464879400884390435317,3644641772358171295239509678582,4660951425692861396422002755540781929198115789632738094717721191132710789058887200428013871123810094808144375,4753995642296199598409037421048,91714892801540740355956259979051239862490114398713,993845969037969559076463646693601009167681156938832378,5538237673630682003736393752207084129766338981408422724672330664728237655963519360443229698207883375044330317554238200315,44045416305794837118104580830578318448437482926915686822054552121078302476503089337460226616887795874055292693134685581187580,254547866806943696446815586572105852627913692399614386024980308985861922020408865626540025167346648831337035091580325720737552893,3044563282901056126135528965849126352274151123523631647255009770143750156145221200028408407877843211425861658023388388147387259001342,231295732292589165783824242321184922111]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 6328733465345824151752839972107448186452524011811091116350943227923671658251442200969878022368699738007670071141227581658230196090736643241441389857527696291436193405076642496918258625059569226000952888077635077526818668951769910492168698198022003623055611964669701637153056053870878601128301386325738756112120418725626009731742608905756389881459880061094267727770230530568137444943943879994149626730469088314781681717005746767405364934302753097408221262658935492393455362973214103536018869747648883917402380747378104707116867200196211012221205948203610743354853263164350265328115697816696490407137447471455895819359729848068390321705268184199217772823944978724691594761566277620848599758975322570210623846390207364057719087825813035301675563058318853164901088308367738588626513994368809334858900398818034110376982731447986025718545016774688192160707162905050204178921734049805056596539263200901643048084901670509183291060523172759950995140165803179903266656691858829495751200874044701303499626561594539180186699809405148278524897494987654811950264874474710863030474151490781685582850819124806797531360951745747577816331310864444819665368722679316739326980701886955546333222099524941162088559640604487593648073790243589583772047342248191333003942115275124578868828673450125956421426085991103622759029287453632392224848723316906036178830926082919982503170029391352384197533460762133504667607052306636907366371960902088331463014765232176031929716243550740392866627923472251019643033964764319250093539751361825375893354376795181160173483264753635594592750207463172666054795063370301026243013365586498261762789735781786524348113495711957845163310674975976396448771208667934296094847269270522025912236050711522829135407770235682332106990603531565199567989223973675722612583098403343271066138395926651528000298796047303603755822590759686322995299349509992157344840408355340258971583104611806950817130367480763847809249423267306649234691069662331899644864484920526243672642747782354294785888103004916232560693159007789184965852888116786714984608914591876929457776106809742744737101463228639012549575456670089053476313421869823495105168840639243945556372941737095328973316915359771731859300746050591434152026284346993599804467130701617893762467526551433179950554303108266069765071178938888338383784372005489743156699380191209352901550666273219060880044598683593121433625724005127987096335884052538639268220888685439829713943030674027580918357732445065465490431590608824590830317905996174842236193457153515265769675423684414654071215111251197843568839800755459140356313097263450768595911185738753173378326295632551353889307804393075143904835843731958827319598698224517046613646925543366090876795506506949934019117732771236713579754168691356885879904916310308095316483074319305949367066632911129499633355696858952615141116061215085290064099235703255930206142740929034374080921118914210975286248793614020993522928146500696193349523671422580830024091771174593902326710239305134056319693497350399200641500747510680786723274545105442716742276375735567338566834705132991925377517263324335526455077650363378232298795574760419651686008039939768820841885921519393467367185479561435467610715898959739573577385438200718073237143937694361260597252306009337760005035540266888923791974861341286988781077017743059894597862631647371214949163550096367194711931254672948851586543811045608855689992840537953970431667824349624417241539739982229122043617177828563948446331868438176289062710231331911308701794079697010065272496776184384786235058290056848605013096210534348889531705500631262178132657064415139059962096989853461432255026094254595215821863149187147339396979341686357194202243326304469391264494121805962421916750103773519600312476995345294953757484221928787247300025472597555767354419948704189)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [127165450817792380289678137366088204971610818877953,42269383506331905562609613042522626,21905774932368840270103697900542469,2700651024622558960846742299249443842988556,69453588510943372952316751291828522631635861715700108661990482297409184363749791247145191346509289997,344805736732530969027433681697278236059310806217347021277853039637619479821005974860811716123715984595696957939358225,41216362199064251453774320310327826,281815159450642974103518793608595773971,40242836246231324613532849448196629,4753995644657599039016400853527,303084186547469613035870263197219166745,180786690887057399443330880924664699418,37159692092101738279995128829876763,312791155355780816750305390406527007161434015032444373789248702322940032911992587830320184981955465869119118664374812,41216362190599409317013713315338782,303082807343622610384487175481714809375,297767842471780714951839303084682517024,24989711416489013764852949767592482,281815159004974887521045105129060309540,30506001937268728167679700815878693,1481004571746467187767210688394810408147494,36997413005813602061590875504646695,344805736732530969027433681697278236059310806217346985074542969026046548260030547824064039660202631691650206483454504,3288119873500074831258585700906,127165450817792380289678137365792894848883682056749,36997412991305459100454209546623542,4912455596463784703273764952631,66696020751470984332238641286424865389959195665997090630244920,66695873625911654418888689622202990672461813574210745392011833,4912451969686127687807693789756,36997412993723310739679069849524798,297766625527204495851613866253631887937,40242806535669791468611287131789890,21905774902142890748511584419682883,43243523518530599723453031593024068,1041739373099355179333773507664016218214481359213566540,297767842471780715985055144992405723725,2562387610757053458006655055005471933830448801083706604300394672029483917570864515648584525137888555928328947167565814351,38944762012252443229207136328718928,9119519460973605978293753684364025425070204665392439018291059977080455955415650576329841361319776495392102994,40242836246231324793692236832840275,446097317110909466358946389,356903071761135192403415331643026676311,24989711411647997950219589423766106,25151990495518135063633940775213659,34238985495089327422093534248933980,129132436061,40288013329350044785251,42090544034732784305106650597812284675209501271154261457259810450468999182941417514423809205942356012485786573416,72302195819536742047304712269817700515227730325940496698243348135786773718587251145435850713602909203505287895657,249905249059174626539757740087696988778,690804603644631188882217803169679537334445883736676034034508282501293177864837646768568997513325745175483130136599154,312791155575956683885419066227118056573561075433470427404555179833944631388203354605001601130157590172772614688316022,18824324472458768444223765541558910,5659071313056818699323128243566010293934615938022514852512622314310901650854859537149228993516076828211758415943882087042,42090544034732784305106650597812284675208838649578493808331666884483743404149796162475677703808578452552346081923,9266303372396970555036846221663358989281184824699209010210265662801219019485313604046322548718824539331598985,7798464258163324787605920848670023347171383231631509091018208805593588378788683326881510674728344099936639628,30506011848043777617684252483951259,281812644075325389539402783025867791006,2206991147198206369505637401433013694905766997897446005407,829419474954409802416448413734490844494884033455875334750359263910,16714488300617575247801397398772393,5138005863614841834119464184303257406641703936716124192988012700452090880806993076398830711478482033942043307,312791155575956683885418944000482899450868248864114856192197381615501392317603662459296234981913641126857860783905461,16714508107658203813890193831271095,11330145295695090796410666288185233365271648952,18824324433768419273541641257097913,45600675622578395650749,2308629783948037367038113050142697527188158,612000591251842230457659722969392309724286405195745140698611695692801734321843225545740465003555913893869874155985599,42269215117471162128203851665414850,254547866806943696446815586572105852627913692399614386024980308985860114215109074262480040459992765023409197613212320078797839043,44708187053592298687563474558115040920938071298454976441948991193310267976013828709720218562592471545459910375540821910985419,37930559479656249563853,4753999269073784573876480514768,170161630466852544761167226254355077842,10055266896845168839516816857113802047068941555473170372288494742200115720386167743969943552097288231510448851,2482855021561657932582475191281853432863449,167499441442216961070835467190312409819,29938094473203659080596152629402334,29856945022911246148011396324301535,227315350190595777524625569851164007136,18418567331989838239479334831397603,135573838564,297767842154860811782640174700135717605,909405818912699452859273882662080868048143480050620591967455439930137814426368953258759531708005100919529,221990000596300724480576889358567938794,304683694895105715256171243,204721557802541106541533055160083585776,112496207391879945482244676823769701351642450470757402611751667,122767925149700321522612780850405677416901294145297578119590506386269644299982792236992596922903665399,2079974648880942740414072582413025898371832,180786690877116401986188172019386981116,89998927832279151373718771348941664189187612622677339944721150,42594070446435732967936653386685183,82372746414473946398241374250276360224035766258698557710451635844014763914081857652619844949059485259829495307008,454174006987813700383617662913622040337615176410717876242549604522486983695105,287035627364585075366723336244948687509388656912729557767782980116413050111399334911056845122364964231951292599702147897990683394,2351395859536136583422674713753171206083588155767352197725220820495814162319910514872190696966278795204073977445246691242136783919877,18824324472457735318339504377699081,11195665625187754118371030811754408379378932490,4753999269073694484289868012300,4753961791635416667837070056205,4753999269073784573876213422862,4575698425240308019120022461199,281815159173333524528423154010167712528,676028851320983260271305372891257136638198111652243823252389543037270160885303251573898658895935424525494175144188689,67492380610014564498061138457463923895320291589826860532875550855183935598809570121844563284393253730724576598802,5538028350021494859183007032378369112325410978983645000348685156973058793572820106150964367581070367363200454757659548435,45367528243376085886427197710806049613529241147362813339419922216179839249227699597398519749891866095952069567137489627486996,249804955202312116957923892673613435251394638751208726975404197029882582573452006082065912495628156474024975404266037411657653013,31072737647331994195167918282727765213368370654249802981564979124250722902881941604802249165935870218669071576360892453985046,12163225700840544483585937144381714395999400986173880146711,169708030595536145454109766326682485647185136900954637135597435849471181916804632271500327773435777459311689178679748534390174163713029937944,131516928048832369220102789758876162878313971868870427865293588811909456296780295929886649630995880730,5278679097571677947133996210971,568963797081648128633392032567525453149089693570236429452513048717635142051390838969916215436286433008412,3000337320195541202934084678187931644152624213477122573146328116728573019142689821483045365507415444071112140413429703745029122661149,134832714892794891364724915893480248397088736516894,169708030595536145454109763864057098370290441157668420371047334734572943394528431841489383919221304860007360112353993668004608042214302522147,14604483842678171126063670352780070,40242806535669791162333527121763111,204715715834671364975213941032007899944,350926333013140101358080030046031256361,35420883234627208649516,170161630516370148104082338084549237550,40242806535669791468540917581388597,45284916424801271274224200391760406154842189500145187160131529934839251728030496618163597191044135186483140627297910093093691,26936109643867417779956117622102846,4922355490000410756402681748287,448747357353957807847528993011291561886868906918093295643363413133436683590465,69453588510943373559467479975818371744820277757206295403591691122498207727198466398330762528718691139,26936198802147352228570121439320901,3733917319425180065768449547079,254548032070935894008965324550932627180788345132978402603606696223761072888280721313930230861861088011830455611967918244649605964,3288214185357366171002347068238,336450883143593738184620015086416489005237227505466883743967252823758413593938759469126850589718248375178166541946512171736341332,19473232719149414327587568716913494,13045727514478734424337981042334009654467327545787353733975,13045727514478734424337981042334009654762817746528887708506,66690969646166463485612834520920711512727528235211771938446179,30505942508893287263506155704064868,66690969631197032296141588486259545276733544048763995127126889,42918569193054416572346550496369514,364891909048585995331683781792820894571,37159741609703309695206124794846061,544517590674895658590253655218350157044593,343613469487408930241038062815040084852,36541956938209240966662420811063165305217582472053,36541956938209240966662420811506031286971317459830,121319088017330268441941222807873188454673724578679,1069699889406013868998261840762,180781498580257865092398186884493482875,4753995642296361760984998615933,168823867890271932432251851540283398302222680234879,220660366912704817580584099726724832129,162185288936490540857092655659634662274,546373807169746272705489192081804803931308076351418707546172660611,26286993318060046824709805784013700,132890598277,9119519460973605978281817683789879153992786740664704616379268943197368431388386867434261182256896626588228486,1372178693654796198923281008507583735667592,850801587553406413176528842217687906439330390968364727867468258185,66502338992068549752119530147614822992599975041931,1677031148742631264828015352998365193968524,38944762046103104174284890556078989,993840120935509539606160410601762940570832012904799119,2085273729134024523019260994998228242873601407157148121197715071022942848724049208172673614231794314750132572987370130756605025819567,774434135626277109190703853460975711675909899939621141171239490824875721898315419212910538178436997693273537705529810834841024339232993354816437,94535416946567030426317994369870859039887535851223910731100449170447831520254772622737324195201664847428763532633737308436342545593302883262,1180426326032734193941477436149256482943926011368501371313136270269977408231675715913128385201826708007373709224412883763973833337897869785150392507896037142731967868776829091501239572815777999643786865209822713605244428467265358655326635091223556754862827570095217540533630365692173311]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 568179683115051510698727259949460742979335793157907782106041399044009306513199619933321074700282132356300347788670798070515245301793376520894413259416295563230743451916194076840191708642488055121923322320388086968378065000777923409842587702194183660707740255151564366898288059208003649614596446324795458586901157685939262519287543466030155007474908013110244431006062909371760868065762176006800557761723555891434393330056333129441065694958455699926486172661751397358424949665558551080744464857792064596772442999045054860172653419566293569257600369454019401763175006720496308888475869235684448287732705855168356499317596590141660558231451998410291723384496739764645657947868284775504003827968499982593275526900701380186447446591182676231172761182062613511274661830206793469264448354226268451772810096283585086030752307629123290469400236241250939872314496378045708386304757912900051713766763481350489853358662404016976669385035815228385129187959803658014862680670676021397928583038024774963639958028984715664892316508149345445981539022663356488356103762197715839126847518654667634223104231030076471315732479036536747730787942992882627888151780769043391798147170619274571054914233120860493759786740881032787442559334600773835161251966295073400081392237388278166090052259452300232890705539264475204684812323657105622275358826421989249532104609944595733469879043188961115164749396608739087655636488303771160945748536235193205433750716086731415832698557276335276820230649761836789125500600150710321272227422866343437352805300701271718002633193927553448730087480754796583457170981808839873798907260396133693100874198064343810990572525747231027676666379577062501886752976584385204557362291693182542614216704030237294887347492251382693553555080847785941035111031170396328266804171995103195601102661236802049256967905895640296710037868214863992425168994705880082350148931114567347998938103686885884898261220643306154663581292194843169755560128155546005670726048575970889341747499651239517863262581936266400360440615866701781939732856609202323620996290571990452544463489557386290555172514107203218569658863162996309280286609749041734541344355213593692645195220031923000180106427872390684171695837048868119423202393844950372794111120944579121772533592905316778399467493878987267118255108068445794027338207047446181640237401659762576085426815963034114902497225790571737970615942052639502454395186937179395206826491973053106699032638924660811474570976485631434925977368781423392816231041955116618234062318211690706572023110575966580971339861274263148670396412630220811371675620964385281025504157731361691163630940282500140653045434577810189879553260271437925889137820353152728806661440828867695798749306111471781942025792352419488637402499966813841818826786333043945827487126647307355452392044354276457020362134490082252627411079516481399260196855809034773753227102310540798958018018799779144523287188625216458132378709487762593594315137512119715712153842327565135080993871482968110987748451163279835961396069114865813831098887975678267456132238798614037366289716666896463627323804299994400187076506635685331257644544139931997063925087272290457920074941938760173255290961383780843554478630316819236759693504969364070170654145671978908800809252605117154595097394259216646096139276773744460877690608194513346028277378604212274538354516349820325993383044605347885909435279769847784554955383613758424274408196354958783253196769151504841064563359833088418752975521841384754206280952357202986565917800612597651387268845138840873301498350475967653106327572589685051081852905848842652749445346884168673725329790671726863372415319298685)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [11539956790859082659329170417753070133288371873946663242809709386922912605628892883807913847632734960423652901009419316332575376069991474,52380593890777320291395862741694761112702749827528001908106641025106784392700020040991523325072718661925776974139357547454586065601285394755576913829058,137394892148245466316869732586806952464659808132292,104211139471800262769056100369912584576042924216356216850242634497819656606555514410177875509872939767980277517072138312342309990777011412168,171958756310628096153643702345564005058006674102149379499271806945317945694888501799479669101074112053737867795823465003248360670,300354836639106187749340168661651130471997748820675220666103122122514477718761,1408686131696665363685989462586622184571349820690160835698041415308542188613698980260541695565796910343011563210267778518491089444087,159516446855584662521205879145995869436,303475802705556403893312766,290172598959535249886321919,353595012795028115630153512276848647425,3288206918668078465772071296258,167499441600669652384740437931504213252,3288099321908715335158465961222,26936109663210968817620531005496583,23853213104339695100575195242536200,91603855032856325218978151996169216792560067756243679275851019,312386348539688366926299763623708007693,4912451969686253803995791793422,40242836260739172444785331632643344,8386827364323144773689526587715218712053580503418075716881,40891873363220765215636915251092755,85176740493676595968425224789799850234339241377787781738700056,69453588510943372952324165605588612075212296964873058813582866300703860662105074516512355467770568177,546329209269126762632302446688593689638892361587204096438724304373,7185372117009398029274453119819309335642628121213823821926423788101111,42090544034732784305106650597812284675208838649578493808331669877639096657838972643622209061094086966628317240825,83235503719086902579236669465573961788670983411051816688167494836418854886910,40891873368057206489992154441883135]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1285740194133838691881725714540883972832904980618751074599034873629634894885651325141740718861893467928077799559587918873037305702866019431922201949444975960428635730945186691639427383040187758163101116406709630763116196441985319661994893741975544732666069572852092251539565381679195959666294933170238869480820004730980142491218754815816303698162996098056923748016840612973260532061783142217998854764161535970703843362860840428262522432579621910215186961231988200903033465273736008049678446790404454658368087212425207698600858440127805141593047274777036718553413457572469406590362470014663031999124943949542353272938009415598180649660126071387234008079245771691348572873535417088224244725258533049050969014016537508259932436898990998889465020181935102178504599589404283763139391763911877735079652840974238039078250877940906010704697880818903298988222227177443191466262416087070410895866469695710942621355038487957120411825517861527308405974765997085824607265656936309849745014673683864635813926234044379422807291891478734379630672181398626900131348004259163558909347220623441039677157602373896628288647982790994643270894602837273338384501603914584180084015186575679819945345244081033452954534635389140629346608612753546600340408786154285208023724282175580588076888355624123085247659899020753875730248791923209238355713347635048286096336564915500303390196094156477313220877118297534877981926825939968335507074829185527308302074203132698913314407869555189101726645781448914246347433124052166598721413761712379112923261618963638165355105125551850924697983092083121552308991160810948639876979119195256291914633464520741919374836638774387339748608670920845577243937775064561784231486287164568516962267897065781368841377105728080974582585975582396280803132026495257058699289598328100902157453336179971471406080542191074110822802727500432990726364041174131964700747660410354144954814371479024054997148862405686785002852163836731871825515420254122722865794165398594334078943945456767886059248386803180629968573297409755294801321082675085902102365218036146251487172151097254658456075138208044093711936498481870549899846067389574219243189194462311420219328055166140558828033924238976981538632081064373414714962674473463208080989968780993289976451987176455560466674169618204951606560353726927819004442671584347337843475619467600127520594375856562400463223375666734241566872547276153350168720294685884875799333369885127093453700584828976563882742135850757695173302471770871781983509085478487854299868517790856688044865705930846278841045194305144831882502029575951791183671170563189696050445950055660407568872320695071399701289249575451191098116023367669777021513709859569650104724756664210016923721518575133787594971518716832305237705468383512396990962482024342672714893214377613209108656596371275236200847292395832635403735665648)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [334986226631124635566177902758120955392,41216391921714895130745019278204440,297767842709465203823068113952579788314,38944732330706457938608985564257822,676028851321021335931922395562836613156967775204971891225842532079363460700019636035708721632006899442879792465157663,13738239137268529531071750836051649342720482853,4753999269073784576075235335721,278644593320595867425281739901218278747926050733860478624069801983688388484651,3039185820246116904380898296848483151783308798540397877651080091878560353152516255162500097122793824711604526626758382237422511562285,568963797815954788285184355259878010837472235955540436006013250027569429630725582404666756894285627498066,3387302585072822131430645243477,1306833845057689195741516670693297830141531,27423036036831769076487460338376285,159525615792347590573699893208706195041,380176407275727795746611374063621244163412610817039970,36348306535165232581810368572038759,4575714142751846661379248823912,568963797515528647426832455054500641670028256836162480827151428495329713110705552672215030536768768286464,1408687486448372541704287024298858683369313095579234826521426246128423793822537709910796670752778828218536122572855417918496778067849,425749668533867650852911887503483718667752542590103903959270702585512245868078028239893071289263108736037481121710448284637664933761626977261201011863822250,13286936263535706603109480917684628416934721419094749134898996629375085656892492520541725577002872636242206456617120646063440680842733425646488362957,1408687486448372541704287024298856222411858240481256255325694016125517036333039986249493284963791472061904610181820120595708164284396,20991059119949718768710536856366288945152285707048101034619836234777892723009148007401417479261471126801468783451888968376312,1075202160951947650850070997610705669116510272981861142963665066079834791969937788207164956843775573401599]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 10378088266870754555189733234427559069430555318909443182680868748936483958278313202118093881626046159943338280866623141966192898572620962203902588395123087646731919150742213783444376305263897449019312903293497891598771185556613520889749976122673793495881160341264204239565865739023853082396008901935708435385743403148453211165053519155676769566181813244342846440253575256909776484480989258243047637473239977382571611215114001368326744649167441197181296196995016956871385111656489389634596281261909620420520390982020863502573123095198300550832619244660726521650738662583853215020207164379718170715713771892205708349131058995817258578829095789226198927138423214858391725939852020002869402581446602499992880617051262474538068553771758597692147785547698531526872183880639529998409046869140309637827409977204435192624042053480339684487043695062954062818820279551243565263237918322645842433517925930933554927393514641345798228789532470367089679677621001956995463236567068835127419095790288681583102714467224010911329855185520606407664731032849119043428453956330443151911292885229399852867229054814087942491578738703206315333612275703289752986819948739359451814888003820478750907987132818974257974895424002596785121537485526419434643182874140793119946018423789409333545241488254303919225837729125147182100666663477455830888277595903014688910410941694740749077948813440790368771746652867237887871202535560055774157794633261573171875907122232978052894290333982471025448253698288353832657589436083369334334526872440734742355863445874191787626434644221299374702149994343717645964170657347014130527970274348019062988114858032861808088742444500921467870325059561335515359374159640743053782213065115514710819381500950878255074639997789340223166239198487902604179386789604144147653698674805731493956274887534643281523378051043204479956844622147407351577815227889082738516064548984211587479407348945325593745030118418083793573899651625503217742015727804497815400631657383507093669283046113926793082234214296162337917682068621931649843515003894465134827832254507575488493906651914294900581834713943483484339095554108287711291576809528108359589696416715720072038688784610338762160218502380134254208500386585539279213797802662162885487595778774041671682168749540006920768525314810530045721989970561868986616892773424675083473874149500839085256403094231328611592807830901296550874013281946529912288130195623402355846764059761755343793505183646758311229907414257920672993528665743004410395857808334343577359794419756564559882778723630334590777720236756890361090791181539507780180720806839387208963304362239216167615476721190902304498330355435648854765066219379606898408946586983860071880272721973938336541703189102500105885650010533675436885606743056084156836204611260747345780037172692350911381017736280001210859168865985743816152)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2592649582828761533018148058713759700093203707578181535270217521667026703432529289951113004388217490518701769894108700982,42090544034732784305106650597812329142087301911196132173527511731156779170634807694403485685880339564072924193079,4660951429247210679720611471747180086822545265656381426793117003177323081743820845392730029820374861148692799,38182514108393149888271249176552899271250290816257076648289214486740252001650848799498953530676874068305247314273,312791155575956683884718073254321350830082382366777971902785245075376144397523753365495427323304952367558785220321734,297767842471780716280275107766333350343,148163196465898444531146533290876502563198969570518662691981903497034201061878924052892621981596957599246533284126719133173619010274250704188666533888347955368150827912775563282587414591283711]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3107610395434724467908544910491062359650529277164875653297305271664269224225111015099493032973407433119978695555883505688163221905914164603088299864138419219687015136595406333697229876428496079335792537959183583132994821129004199079570710943285873052208168042592289666346888941688582244939535310149778691932127026610677353760633532143374232059877621506492561897519791332471298738558131501669300290376610400305401888895491074497396080287186801540784662518979559678805427793082824370467907949624487487498777462363250553343558224462710080009323752419026394200263531898607076525730708515793956627454545298060823953448030772289184248891452448852563219308550421560816027066725456492670253106113846749027102712659162737425520071284119799049130209832609856429318343845466229906924843609574139914470872903486268648179854697091688641842278909755081938276927300235110274827800930668283718659932597204919160499913829764702082918099625203020270608557533760647170575900865462129344939594744919852409907209339495774829071530635450370162231702982209474723456222361781626598519279692941819882207123490042353579841915227674819338185864906384314416070997781650059130860577622773029033599186086613497693677685768707465573644382302780624540499362890165292691402719345862796467449587347441639740086408932122432400900674049769386635708204392607236764317960847125143278020983408895150599145329696298979344784382333919932487735439156374002662239229446791383940679347833887882200468740009636381414963609958263534468220338253921545399213066510949955022041801381873623492780055132002831259137714352527715929411602931868631612414794740423966909843229311675601104125432289230194243401861580812449104291035712194537138892943699504556114549250798218421980742480966415291838161408744440336001614323443112349782752370385345464028047715488605672413221859183600510253003660643051797676868237045353643763858447375032701870228591488081550088910326294410766979871645068636429722732141865432441537742198589957875878354440703829842051306638324586651374552421594755728528984932387330469023148781798794086855784872090745361916352841217033220003435256677779684282008142602696806376669067489941801332583568037658354123448860215227377527030090885328771260674291408183358377575419513728340568057258339111090418237247596568362934758837664857619208154271894724650694493863126402247712622848666446214679834270594780523542703719017581786308434680825902127160197875176340236339073577408041824429509501469897810056326130471584983641250368036081307128075748314217627294258284262294838429251139499526799966134564084629474389006959001090885474188463070157003697609310432419763828347594623050651756534781856851226335512421678771391859753413935872654086746695329)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [22068687851214777970012095779480160,69453588563907305594095758672761620384790677810555419725077107588748327783768474540099608956368954096,2562385146778979052109177514945104818487462086464921888142610326034405327461477015580414363654812137847221257258829718257,31072757821159166749141274969596267966404827286740527661573083035127084092807705238516873884504527345194147413554909088424690,167501876292100340451076643500984902387,20991069220409849006629637666205386871791510976573532390923467473008964810782875737734956911674545165524430374036628815586071,50623477477559819040309272920502516959045717386262088979620649,304682514447501226651427627,167498387321469008114799422033619985200,2548196547170132843283791227496770820514611,99641144941285740766375142852618590250135326981936789975212853,37484250257424161011815332364722998,1372184008619549178019808783314324788912952,40891873363218994328232226607899449,36186334530543126292360011998667578,13732668690003615902810059699139143446690659744077180904253,1677031144685535290778904084764570642162495,206045106079863439670147307086117806912,34014232647260450506971616765847073281657789413167633436292456676602258243,20716312328555831990050628174031976477294642948802274263273838288764472703968320907203763208067925320372474265916137780907085720574862152,2439314166502383288742703567391698418312009,121319354978374359577964099074269142554329829450571,11419353720341901573870740984030472235477672783,167500496999130118485315508477549552466,329669314529122172874451501947819565907,281816538654496022417107622021683225428,568964071288992017101561562890119895760188254067924302905375992399847002594637413025172875669766389474206,38182532481025285346303248165315127597882351142192847731031771939499986490655494192715474379910578749313843831807]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 19671725377046822651205518479946533038102963978809609165861909823370844379364801455934723790405635725989332646610375773965859855926544423569261736837177497613141349706406124658817555715453866103446309833613936425980364193612525352268313237053998133016181060732232141054658196029445228345738127888175715657236457565443356012109626439221473310137595595586770945733720546387274020813999424003330291479354695114952932322274402715243321032039150888497392862621575540434966649462638994819772851882613123118739841036979552515229723103927783840568978361210870154170176727626997496700733272234386193943287386160366724503057375810792211944756606460791294377922304468461244461183834847391190289000348077200020190873598458712602416198739981425634447322521225821044576080663685155087578811861809239265598974231328672177101086728138077798537600403142167050677067711508363021990309460205234198739381435266068755894842337869744517188889766416813487907143534230666985848904841329950250645149374151622187350028661997931103405878965977133529321175396747913660643705733372050825541487176990043385332440759829947190572000141025297866269916275052675561854439987990557048533397926641865529544693261755708660538163037942845438598185906854233119286252932823474612364753813332656028292630954524259456481694348918962156762003096753709221591682043882989267084493874198941028958749676869517267079650139085890384672707761868287433259130230435101676227630499466612058034218211134888470233654702145255640157469699877599973011161165949657190074713315217915041914367519049076553104596380434323995852480009494379514813186145872430688815791790582460766123540740810601091712210010154183316398335407631784666357687783850891241713155074596263665675366848705256483528225652462529909017860212745602040806118057149328872088514178326628391354406412656148617589461702896688113443043267279252492826953891850069546331872558600190216611969559972333196974588058446080451821652695024754834449573716544895100062491809706534546593290923239692327403018590684110619472108615191002216951650475398727486523416498019350672183937242635484905800458030883960373095734611662191148036665742314946119465536349585130345123472039404292496570507521715614230317094907166726740994815581407055622556619821735639129279737526288890553538005584740045177709910277061970214621768010051801016920417676526450487066099962741077048167824136971434446846979865628564017429881535122617638162709452230146663124477353479745398317631569878040764494599497053587232800235199855035567226716236969195756968116293355989963489314192746440764637914094347841140614093913881777907944311575549609994251579338824366102199111911839370531183800467508335466987258447413243974496474005010541556824684463622166741935248340929493324747897280401588503491120026086844846798822373456312975086481418111508976507873960921072)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [69453621983519533337592964219985338837913605208372007396268422046415506699853525232674702358411846762,329669314529122175530890734953051891049,69453621983519533337592964219985338837913605208372007395643919513088588226659293911134764611873645953,171958756179495755854159912002301772663475547543632806605684317190837895656703224199724537771489131658421086655824539026070807944,69453621983519533337592964219985338837913605208372007396580632479194935423835025288491779419495572937,568964071288992017101683046396652520939228867581160529323965745692821267575780212370587193574332905399805,816230928620312135624428069052174649846440395352063096103128245759]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 24363363112368974618693507242174243756805454887613386226517091876122730660059757821366878081047422904945000054414922433866926379893941469566269974759492099129115943918808385858643779288173268545180680484571746149655442851018941288137467423662612253367145543817360821519352504090776161807288617905945217981478108511819126818208818174493975092077271314283645651104593926814159699830178101482208496420305768876450571153243948766465941518645120771446800441248711654670673235590440136070182794053648848643789593286130208142625071588762595932878585646980631606809681396629706885830678192740584800707698400074232418379551896988600307933514928307105508838582342231144535981494985844271207954034932839318944739096656997209211352085746636511260794481500272146518271545614698178657092314992393708712730739201319853010355580332571464777301526495933925667687954114023921009553490019013622994880460812337831445875919656384670052231177395861950533499090520337879838570321397070449701860810474458161314574960810307727085149051722686849384614684128527031666716734188546003336501230230545996194251266384389784407516041723834434814884302911112875829084917894792999736570457727753381865870829286995114135685447155921550343117549337286219243489490978574251480175096891413467213802535531911373337628817893353211632484462448013601289569697436666002275976590930063173653840088347159939322831943468599619501516106411683620526350159380883391034852959149833947295703386400733745804815366995631155451125476227166276441634705265378861141254030419366561594830376904218030654389003726714335728738416118869653909807771155114220264726217258214424852617657427885102702926853640964775558987604734173958303217913936259684588291511725720550942856600015623677032964200260748912098705006926443424011548297009857519892096862523795029285361415417549347156414193098815905634653222704021554352229333600708822901282849097150597651027550027241765404756774038208412909258226963350639381009383696262063837673322017190058504355434215942429431847512094122407912473415735544906125317244870356329364597308202190663017329087018600558561326724130793243505459245311250874838868316270211060799100621599961394230413205263792049852213850144981098404984563602974436315638495237629029029278371616534748604160948346975552312312804436949411098663896740313454533858512259535816618519144877769713789664868759173094770478207512446760638964890584409944457020512758592150149896627900278047586473369603061492386095489775528980663828272733221424646354669775857430680007826343107271761347875319519703544029051558571332417733783718562947976872800902608494573615158403569682820098535030163223259453334696840947532289128870670182329696961620010129600016379032006976022618405283712710439525881706977944193258148845621312670256554690192846041937243146)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [8478225339785099284374141140134929057362500635787598559038559740983859114600689325972443591976598,26936258217225494326579274665305752,2595534300019553039430062128019244372566151474232208371229598407326626747067965208980228164467642581213067066794164847777099991328414,180786690887019920381739585985157637793,204715715834672573900997509266607875746,2674044787859239593324167931555,555406625929587861350407784037143353075366,3288098111949878052395382515370,4753999269073820604859635639979,1408686131035609394901152291100224563089165517289295791608818177197308185482254611427387232223363431231297396028228632556425418221228,993848156205877428237341806108847068824440280237319855,42918420613646249808593350545286832,69453588510943373620227765855923897856160210985855910196509919935653273196429257527917537429567940273,40242806535669791144319127806846642,10055266896297555155013064183830934522028666099786478778920318742386161037262891738464537267001915281024067251,69453588510943375320240903202505352586859984489408298135078526802721778198129722898494941551252317876,69453588567986350900782776674586156084784744894827085940216903663642368535672247456395150484433905333,1463414912705849024459985540297655858699734500253393598182079068470316672439463879656565665066152263747241768346266539074126201732223305653528251,38944762031595994302880543442183868,348932166708926524136348511668171515583,42837360299877385333459056964806336,575683852328296256066430782614315773120039052274014412320474128933521803152433545294802424459337813567169,24896888243343738925234406774404706757189229910662760217325382648698389577287821888859704548169228649134834706187926205643980575202191046,297767842471780715394615212848554452679,8478221260242591014894315539534347508991149291745427702369506483454596625019354263142296979613386,21696115886713367581569410883856090192613504910596813965338319,20771544744014151420686276078544594,303082807244587406208585174108722177747,877076629774086410166747934271788569830662515753605264844727101140,70273907754908035337754253172479010239559807892047164883351986074815919970849269054696635127249872597,2009122807885328968551752281799727373199063,38944732301691795527985714074494773,76360477402573207041566246266757850974536143368629689404701140614940477855585546784623636068800351097883728127896,23773182456033116066365503449166288686353065937,34238985495089327422093532638324690,2836892236375098085187023115315679240300502,76360477402573207208440233448078914108178658221943412815322228643923462461303079390754059518986011536226156390359,625545030881872990389560292127590518700376228666874558694576079715907323953330528028188682388146658058073845264394201,14986318988000527529615817974903036794055260183216234166603641164526938771762725393822120927143904,14986318988000527529615817974903036794055260183216234166603641164526938771762725393822120927143905,4912451969686253841373817513955,8238815992433418517829728815608389147377965281961286686142035016501830914029359736363224744392471705225897956,4753995645838190659735422773221,4991680133380983646120796530662,204715716399246984997026656185748170727,4575714142751846661379519195112,34888101789465955160890588653889513,40242836246231177039593454716757994,4753995642296253656997729052651,1677031144686099795063595677013812167092204,312791155612668341321921083367322365538020274226580670420997548195698506918154802956834583246365744575387743262189549,3479275619725248328994404160306048305324992495,4460688102808745235149595802857950492928092144,2967430407258006159068145383198879702984689,20991059103942353009541004883093478108334417424759863425026814671281044482384359405815935035621639257253821954950223722817523,1592402863396037503262206090412743334003972336822331382,4152128008698785462276808687237191562702366871724564628453667954075639,2795023010430182806013954079703326387157314282583679902134332427409490998267060337086048703670661459398618730099696486378839291832312,66690577303360200516638482261790904947753847081882024176363513,278644593320610681787258895077478503097490095657249629731892923150941659703290,5013508843535091551909148917889840737063158438805113508180767866899129123719202881175284641423641245018708068220419549179,8117961297425506150282801121962150571137935356,1484768762309598666152902183735459308220514060631025661,204632709733331668595484455248590324832108215871486,194385115160649109284937266895939258811567102306303]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1463996445941878126988719133838238943486450034420947121404489787833063598915989659881150604802860305583837732275777349689253845913542876726208351802711429009795665375204902737241965155622152990662285057455166308707912815845715249166250317325869707312398009465142261353138494591204682765999335322148376090510236916599688315621607413478197153750939177632551150947415058165784981771202108395757112230379880462546751527912770187441437916311734595158070768836692692803470091860986468585585513365292245062155457822883288401642812188988919390702776556398237903358607557321566893063641880797617414677017951564375521000039545235453654611728170344974219861017398967738093679478989322755465221573512712233380123957437801138242510427751645165007029419003880645001562931745281219199416599457946287293947423522578767440084687820876131077452226132779812305854063093065393714376338175696482728619121942089081792629782086358960766478229633140481649411698146457470091631945155013571818522038504138924810094580350676717134951393179548134811197610535625971231049921809981499289617415454280924673634555014959840449866300052218735993528119209457194498157588762238922872068624414702334851194791994927667270656161107076243702815732434527058827250177214559204301337217233762751353256264131376225865458677607494167172472586538036411178060379989462910160133811865157186149123399785139297591113515008090155044287491556969178926691331244089159144229421421523626816365565950850123863828283413487150857232045763600797750368040310274958128597180341934932609830380092674492963306546921830123648914367268451785816134058361352028311257303324909704892377211682748086027424540276429038447950574082195128470020064656961742540624726470897741042783778355945997315022249415462842858283453112649281227902991856957881149226905109808919139572292166876734124375369478121233208535108254750210222431334850398506658908788505892242099271079921802466806382131578711554628143912538447156989600329333333355020305940093688225320206831114045665337116608663644056754269370740286854312420220745900589982004496060530448948832174556531564591123183392065937058452581516487353783158517528532988769312832141444138157090467849492676191717617055034091012941071144576398704512976925767178274384089020816777915918483232484831761419993876361662089457734339302617117262574322810170017793553948587030056719820268273122024208898981243608798827176531733163626242689163359672795018319811223794440766077239418836502817133377024134011209995738917993468027243773596731696224448747791744045663564003209467697752606499577380998030211420820435468890009207181968505588271617279007056327726903792773287136699094077559658456125228217308498878467520351189042220324435144792695884074203695551080775987834942979031870795980248007174602688812908318508868332203963091348656062831195028905548991658180500689086431209609031888198149447337175310786841730949336732070311325111569254155482316373903713028446208549027025262945074202922852482611757589429256646429582724780286442176204913229610748564029195400358722356465264220)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [568963797815975158644947848334614919059086471908011761810837827601383256458401131717352989409020515297346,180786690877151461277913023620504070213,29208918073456638319475421128960071,4853336773891906512151939558217824079709323619915479216113793204594760,70273907754914997984717938148335276091727705937576295769897073312214038419916858028384534509335455819,74556796699002082770026141793530869882195269226661686035262913751853832256307747118545367783953560986602711394380,9101171472046152681887956761720338328186959549558948551630238515807571345338072510512194678723736498765670477,38483182627592176467113230653382593995533996246474833118622033457011598427171563977679408138544358964309205821520,4697654129344748103895658160159798194872187699297552289777855309235714297136457216918449591188931998537328721,38483182627592176467113231648271915253451004588335821850561591867583465969832579187007734612427538270418230159442,38483182627592176467113231648271900426635496691104262150616653521254200876748516298763838476080716025026607949907,573444107586028821276325459002072253762709234804984442595864224805197441234903607824846736504538378905685,573444107586028821276325399715617055082183553092411507734811233294921429427966931438654554093876177643609,4660951431708335000429666502568251779640889813133628487739825886152116808436237286469612465168176751956830298,522115065284854447754337649829740804003078047346530726810395775624324621449270695556650845002235719286180847944837211,610794830756592010237132130927366991937270721901887887776465495728654736397238184885542105778523284927543927264880733,573444107586028821276325399715617055082175324966851495606902125568636723180465207184934964744327557916766,568963797548903444863096675091922855828935736752733042092120600124791190731010077628696504348803753683039,40989747231610226662636835767914031815088738335616376903985495170038843643617259250701488456808389503919521519685757156042848,69453588510943373620235176550518563567987512914161661467014958466722212782405807342098227006957267041,4697654129345482357603314404073357238383756693994739885945708074294409526902481556603300999981900500788422754,38483182627592176467113230156059357585747354091092584971801193356555447629823846537215431245384861951775830288483,610794830756592010237132130927366991937270721901887879548339715037168942601516296577322694409747124239760784206440548,4697654129344748103895657795894554087371427424751053522433407852868625247120512273156925247916375680993044581,44708187053592298687563474558115040925413980426143056221347431426631655536917934066896348019556647337498345848653622290786406,219335195448358231547054783704747583591,612000591251842230457659780015849699348530082861952332541597639999340481076826593237511706653262507438264988955945065,74556796699002082770026141793591578285077323260127919219851148717686407470028126478584486921757901745515374159978,568963797815901824353210435384063121689703306139934342820501842432812863670021332545460471335603786590316,24978190467495476760430668757238696766329661549,16459175101320079841141851088144009544274651296,826535263452120697068648518281047767149518824341301378491874205728611412044440907516019857090976560556318,100895417901870202278887758579229463763368997111975265929183863003980885259331165468264127317869177119,649255884387178847676770594,2562385144975188253885523998611204152321994775049029295580898066259867892776831494248492595630803393072632065570111596916,4660951425692861371978566171689227223550622686637694832181545483033952347909889294800476024590036472252442997,70273907754918976570609216441472519149712880504297099419103452093953562131732003304360634776339720566,568963797815975166602241136625289835870972993928838160022114622097735717437856182586938141204663412828535,568963797682410783748648264630165472161460364644189082174949719519672799475133058654470528257987516148088,69453588510943375320285367364772482005902635747651634291694182476833384174720874610753980193034054009,69453588510943375320011163555385369230470029949081585525252866473358437719137840044496578173670107514,625545331550389954319671926292982033500804587876151883256958494186207599646666403160525211236259090102040791181535611,69453588510943373377342271329656298311008123125562678882846027421218916467325430305592292968461609340,4660951429520617020318488083777248492769896724451866800329140013921291039217830477067683476515591212832500093,8478221253777267480297162816318026774062043657172041841946598379805770130974940930441763105122686,568963797815975159639715826888276845695621519873346398615728510934867673271360506082705183029196155365759,568963797682467820755985630240580988640735827232698523289972365734690611407714981330863901685760651274624,69453588543536945830943575846568057649881718319095192832951612063963952448821312943324428209370540417,69453588543536945830706433647810034081654244941797399997668115135368720573668503811276222119867951490,8478221261734560724123675466000494253431611812047162020787276729179248590692813823198764220918147,8478221257755974832845382328757436268257045091243512814408494989655536775547537847098497216653700,69453588584282638711458665364733721592059770183238833089544393668731492130507297854501844133901085061,69453588551689068443634068411154279813013425964735137878587818963118364012883410739294431768215660934,69453588551686084504215609691301347519524545039694535141683034876813721229022051782312356567962462599,620619780107341599813061336035800611816527506617228933990710925928181347526005404771473612030770826639105485749463432,76360477402573207208440233448503909981821592397389580650155076184882002003740827916008386110043279380816280529289,5084119701715686570271008768656189315191435439159804912607674719841445282849453003949647302318826768369857223940171213194,9321347339181199526631240429350830891333738368152213081307867034766780455342439230150193005262878788078905739,536890516939989891651416689359617874996453347713959807930929216801138346653113396323631864605543321242633228328741260,80569065710899267910847900695608782531732021530892405164100817841763082055567936918259400612941727163315447245197,37801303154283189963647658679895349116861401925200591164285828009764544731715130410679774291895368768183970191,82372746414473946398241372260437009306224763044827567525887156646233389973754464538089052912914838859410426669456,9853439018090428861991311945044348156919441554446110183362559050238779703748876237995038421434095954020116881,9706655106667064285248219407745014592708461395139340191443353364518016639679213210278557234035047910080620946,9633263150955381996876673139095347810602971315485955195483750521657635107644381696420316640335523888110872979,9780047062378746573619765676394681374813951474792725187402956207378398171714044724136797827734571932050368916,9486479239532017420133580601796014246391991156179185203564544835936872043574718668703835452936475844171377045,9559871195243699708505126870445681028497481235832570199524147678797253575609550182562076046635999866141125014,563283378389070545423866505522641063079751393323882298193835159852235872731119209438662837138551318935,562189619527489294404800104720225616800067645939403044684824152858930407342786660187016704114909358488,591068576128544780360652796224194139820677087233807688373489478429342563120380716809476827343597108447793398052661657,408845420167892330878029394027497531390865105953885094295751495297845836004191538960191528333598415452947592723409306,5084119701715686570271008768656187824253783881086845089026441411211648833067358743814653058784435388694174475797726865819,689573290951016261588486247115889700822033237767719063174777524216377554607399982136793665540763262709505089681336732,38182514079275919992080821021615264863087600774331668920020222302179556829170285374048279292109110623990693603741,76360477402574574073269235649210583788428091881983035135595448872713243962214553005248135678752365793619367537054,75759250501384472633430338871375566663487659819736934109137984732475276846583945345867809146307442071245389146527,2107400926287998789030037512388503800853332309677273157136701942965564909668267163874129139079364212948375747049180286508771496274336,1191613656427102783389511610013704184483347040390549195805870837044289699420860955251803161525644381235617,38182514079275919992080821021615264863087600774331668920020222302179556829170285374048279292109110623990693603746,8478221253777267243154964058294458546588666359379206558449669784573894978165808882235673602533795,625545331550389954319671926292981972792401705822118417023773905951241767071452682781165172117121285761281878518770084,38182514128550852567871488066762780133019178463937254479833634806778500376534374880244975822560360443399695870373,79967838809709166604508193662830712252723846798371876281536023028242695582137183834872134188032062611181227059622,20991059103942352348966362275413359575211412852331210684711588561864436628744499063929533517687748646736785409558177225222567,655096535529137492824131122485909194774313752972262413790959472114070056087778847027244476326160206009037606877243816,5084119701715686570274836624306699388955337625257889969868102745836798885427721730051518472412195199788865808063671675305,74556796699002082970295297766618759039041495550097984177106886992625344243011522618004109155683373603811921865130,9101171472046419716934094449686662743585134037173970964097480046571765676374836548127348861364655453515131307,8478221257755974832845382328757436268257045091243512814408494989655536775547537847098497216653740,45615444409196395885640610020393878011618537334467269375658869039763152108181358494868644666874659917226194658892445781174701,72151889094241677377785172368948981774201499475758965369345104213760177122760787143626464119720343300536652638638,76360477402572933802099635571588404598868824460455279211858569772499422286372371151609652223422491129280513288623,74556796699002082770026141793591496762018746006527144365397812679117033087336891336425501704269185924301179693488,1110982845708758869814038195178343349965989832930863152115481689958090030925271129342318944015475355527601,5648984399470780252180428871556243907033316012567926775330383724106176275605175604604284394281685457882123803630483122610,2351395859370680934941572183228283749984047222134779296500614819657820325307412626740121502055446870463612157668276577129957897120179,360143129065030091106185964888672027184815573741937902382249837780548417047415882055714533570452984134458449949341867613949634996,2950292513300726506341875424368001246698009180093955296315390671098252632452455425729067313230884580393263935934172808976008426400181,2562385144524212933223432894947919870020924420450587241786082588118217358253310349940827352341069528159082382543783307702,5376637732640971327893625589670204888725278677602012740277808763567206733693554816485680886434513412410127481542352677303,13993054128821055072262111218211103127635390934663098623260434143658039251497600024342625791902030942280891827615989028233455116365179320,72151889094243864628509955381237604693720941297921717646305407221192054175689473256860378322469611367189652285881,9247955383469784236639183545960628902293117887714938364593968782600077658956265024328021339543000684416838074,312791155337428336575126085809072249758413625764463992680185024448697400930176294453801764851349863084546841974516155,76360514105272211220626409297536966182860673171203312746876331725455280550129676177599601776849839831823509727676,312791155337428336575126085809072249758413625543284555667285471827922689500363865179800470647092633165025363078785469,208512755167798028472991454872654425019553168634520450581020625564789900158832228845623632116870544740769409119357398976039070142,5497680695676607088336768943016934549533454376036317306383013889577848233458375154107644080850266825955418193705276910015,591068275459996464105512845353532932783086252335058844795679332366419092724904281027592992733154342343595444622436800,72151889094237849622230538090877019798917140213098698723071558416323167783812000860256565715770875047924400761281,312791155594315872084230335392130514060717398344749797270611154130483755112837543691376852744526631200240669712034242,91052789640346648619211498557200167619279734672955801925403089290251159220515206972106881710856186307,40891873363220322493805533695617476,2700651024622568823261069489825866424166854,2562385144524212933223432894947919870020924420452243876630028899706759497219032287062212813901197796310111355671414942151,4660951431708335000429666502508965324442209287451915914804964833160606532424430349793226272985766089755568584,303082807244587406208549013370039445961,621853948683808031190804031696825527926358863999938345023780011403557326329819949168839831378980949602399196826151399,2703766226035340178609007602152,83124280040963213936464926948070739860496647053890255773819976461733681922050355418609542134235735091738413476342,2703691271601398297290711607799,344805736732530969027433681697278236059310806217347021277853039661566549880953970091694409029066503806521524848011769,43384551992060273261010966422331204134692916490762714848272956398642007194726142321699617441339962830674875342774069553637887]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 22734286514016522875436956547472865181898930377880282605813088769858557513226125771214774885949438117978983495360867589706815584983497879223097708926760766226657937171491672242371387867143273819990022067556142727532204121656514514243478609218734892397326511140322045406687989323458165716527209190456478098225531370639735609980317660190458812433311199022848410479882138994366748634530018023948715333749953004331849842145752097587253106203251867646843879110878787803053951659978319428934210130460061372520200359850406155914455011505600768287794832647477287627502225626752621559502060142533892909551007013852694231395265513551850027650608567305141400974497043455808031791970527959482531970273143381788293382963159489726719553008464833273863990112244580569574459938486767740195739316670854353648322360412354449534323163244241808932631588714924852626852769347184649338000910670823155764749831756157082608481190628180458875235529457582337930843678681614945748645917247632911464897547721352296135008136205120676075034923533903568405003787041157944060068655228539347292083832716886308235791209757458685983502596014673743854599460651432180233399119494504822488869254027389561009035867100355532571160879950721424435927942924027821436205142998257184803978435508957403008671534874185081679729296658805030838953029228461433015875609314302468812392650714448121875217725913909088327851798164132396455758513755762867231263486297653822448791850942406458912718800106845946290656321679246000948962203760651074975165252456498548368263937836033256706968569929704165362718126028550878099283764933500067293397053869955931336868575940442661134728135571357925504741362853760752752935545258600152228522967699657169696302488423921148571744640065502585836896189343502314923626055251193529617035043239537793221067339406457284744024545099404404694013112898871530889281069281544577589737789602577180037826893315815876095667961975517680741049920948847219934064973663514627018827151715563118600801181390349727848970933880275931407187707590315758341104188089040895134383863890978693900043161000263820995280828714718892274458533556847961044574458274320086263211435904830154800565486933360243981057142093499796324829825530820331434525040265264603578658533211105944882569815518691031470652451781546531925231031301647029741725533420603834106210008874198389404415245523306621876921844788579591952205016842672668025998349398810786818493468470519394208000050954925194883483423444111215773185897985717991825109735569074521009031657223520633342586768259303336059827749963210370035299510523682002189621352164881665962727094135655366025758497528081708849588465804198169495246349323944192669348953478148916014403516181353868640130765971499928661656483053264641870757439127720073893564629949157600412016774605836868746297923801678016316085069312614417620036899770925034490777719741044277235399343517281018025570030939531286006455689820271230188210614133884808144594352003251681184316562800017937350633320397672570899830192380491806190938928316249277101100721593268047640088848241269149700464326110579676350282868083235641105712795281036639315547036177010362912767466308154550856152351859941923971517935349204774268870196347953261463918691655393404151882212996345805342914658590226856003609932595605326092301172789614977796276042071898019574487273167731792136167257800128048330404044766)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3022525432914158527805137912377279262828605040325294962770027170106117418582790302664663719528432008975268053890026235665384392993318,27748455837439738582453207720733406,26936159154215434277492537510374111,36601582959330547509986,38182514079275919992080821021615264874848176603217238342480937030921878087670618900598669827208924844866882611939,38182514079275919992080821021615264874848176603217238342480937030921878087670618900549141345157505106423140428516,4660951425692861327158303347365144638042990308009916789853630008657455819254607125160830748581519879997336293,38182514079275919992080821021615264874848176603217238342480937030921878087670618900598669827208924849266002864870,24957425206976408823368026584671951499514427210323865627428368556725076704836608812276029117034256475138856853264243080932071,4660951425692861327158303347409611515070715645462914191595072096757331222629260712941962263269426700730084072,568963797081648111225378826582659257573607215333241837547546522745163596908872435429778306157217004497641,38182514079275919992080821021615264874848176603217238342456417102268023865936885348164264880271025018911944977130,568963797081648111225378826582659257573607215333241795636064069006860611744111291727859518898383249058539,38182514079275919992080821021615264874848176603217238342456417102268023865936885348164264881304060712432500321004,568963797081648111225378826582659257573607215333241795636064069006860611744111291727121613106637848029933,38182514079275919992080821021615264874848176603217238342480937030921878087670618900598669827208924844866614176494,38182514079275919992080821021615264874848176603217238342480937030921878087670618900549149807785870409011688483567,4660951425692861327158303347365144638042990308009916789850636853304202132072373699721037157985778464731540208,568963797081648111225378826588087343148292238177500015861240472048080404323042625810864246343513640381192,522115065284854443106262977514600226849130097959798596914361540317957578774676610037870231589490641272785633143794442,187581813789535883101087581871544190553965900784742869961066254442595443641129747880987233456794283847926553881167597250174355344178639121267,8478221253777267383958144570870952181650984129943336062066534007507923811499881009884698855451508,2297891170954205177217217211253,568904646974549207287682675247597654512435188338059926023123581485522176766613888185467731132720301448065577809718156,16588309264941210091412085138007676200200673840179333611105487940584236931473786771870839591775117,620619780107341599813061336034309674231665677058099481321379183496735800355228780944639042526118719344915305977719752,135891429498405355715893004961863917052322788864372668862670191504512628395898135725089929820027071438,1113222590450879636021154656548431110966803538464531160806168854401599777223932461572064654277564566711279,9119519460974340231988978061631739175179051638354830391963275344519976145955364314218089715710902374735391741,3000337320195541202936639984262416164715876328557740286508556136734541723000619253017579367509913564534840324825138050004327979920383]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 239035522809195230460515831457619443757933183339691599802969913728212197123477734719210757028438478216055686521337562026192082637280074233602835757929389420897722110025835520713061209767491271032728873200148530899654573933885158662825487972648677905339796581873813452831655999505969073235685808131412187688372725874070954945245216470686295638904145926569553030698981955081768311798731493704455631463568872928645736640182576632066166409906646406231682925594864193448853115851057434962989258338046735761200756055669970142487021082615826130209367566830147274887028306943539757833003728237651723963753149008067563014438027027850127155651085423116275288785459647925907763065013869757416559261976791296231497314902188985435953811411626638976806555884964902837411160708336793785559460912815829114128793283717282888512640122258399189384022115916191883574395012271118637634914796716986980685088028556461787971263449997976169544172645418891373786753621406160691210519771222011275595450622301245066355074210056477816200624059060841593442423806311225985347708028000443599228848521105845659146017147794165475884053605705093118696721944062074944899945564534958853829132401385998789247315731022449075258262437972269422414084903621363603495042194468738409844141273645226174115988382371050396392425088102845251664088020336151237113643906123504352980992077866969966082421248507293901896968518007989373121542963829647749008078920197426273490550776024663376954121457874681648995685422280756534750521962104104696635977314917564716456678491645566383885265074841711133087939493702982080483756031537365135124562806652765734787670690808256802594734214648586191057616296832912934597389861691651370816441258590646671031493838263842499248147479907358071112542565112048873713884900082799890226642477303987930056741978650670576553843915852621583651182078760391714758333895556549892706057012760229741915713731850103618548326393736741146095424961682763911499974514597335491802658245851354435384462545349713632456879622942461941886534496099007712337777945338307433630516798908480688845461463481054562045182729430984399231529380694389639078802966674606163576040381316860837181322002448996104858105870499045629380334771136620423721210136818374707163546168246703593778379645335904898374929011081830597834142501995054688071073948504331461075592453200712394139098521179165635131584547759564888759822439614224400830823289771237331821942127097471941517310721638176904912783461538191776948279571888703540902372583474828934515977479127690888989778298270253513467159577964521470046355023726873144909523346854596277063408984266119579311366007628494864046322720550565709259716518758632737404471622668514229749155177086039991504128815509357673863552764564951123381297881576108700966566245183688542468489533920537636849317987359165759180903536217575097091426579689313403600398807002422981584323358773108170747325770924304540081349600676526054376123235289963956734526785)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [75759250501384472466548197577541857476250561670433825643135952258557326800162780975887209900498181054486955535414,75731418342889382409774835537695363255948435803938516237397047,568963797081648120676098833198842248815384766220147797615360837053288498562959775404184625466936563706938,522114764616355401782363735774003021405125901848884755887630767532142296925329642753412687129500927168093085918932030,826535263452206253576911567540036099132695394025160480416497819642094564497772138704642866959285202562111,10739589446477947786052632839561267883543136332434636949882978991091869185922282080146736566086233836326438478207678541678498075790385417975882689601,312791155392479034898135253736719256875243502813602208933215095978987779835252139814882876072266454132543932980112450,824295518709942892859548144369512069189037627844343530647297715704575297996683207906030599281246749174851,1131140548388302069704460668438356962010127929511079110970986113387823535561109101324094124701937135889478,4660951425692861327158800913538923807704179829535641693534100352922750867668947657348363192000589921612049490,8478221264719350075083031396661365799356369965211301476688123557094519376764321297822805336894776,24957425206976408823368026584671951502498548813288541907795825209825451752524813486303264969493961604530551074898091538754874,164841472743460673455590345133459418429,8478221260739914251321291063841310748738562314084815029376210347203460090881815501083396748193087,4660951429520617020327938621651237192820985144883928440237233808285821390112187122044310536945662480521211235,38483182627596004523163280927406213384112582442382870958136260101412173962807219946770908382733347914827478183268,38483182627596004589929172087745329347647158325688649564759188172206900513657359314810109863776471796694510579045,69453588567981377546824016394988017653666302476982805087095880049262819911300433403707352758226103654,4277166614813527618086669882227345727647991830941308337269863025684586965955809539757409546041843368866374134308941180263,4697654129345215395893457868097332974556987724477973754173131597917686530300895438092348464646358899015921000,4660951429520783902469729050155285181602394115980059530669151535388963069616689233706779227463277556967517545,4660951429520984171625702138044442027828717552278201374642392306900949773392188692448150957275894766177987946,4660951429520783902469729110863688063656427582213244118904117367964176789996049272825917031804036469630283115,315254232085266467959961352814565135810304633571401204862722603115277685212453709827825012027624804953580628877618540,568963797081648111225378826588087343148292236972198390976106556855941661904504647759604888687608361758061,38182514079275919992080821021615264874848176603217238342480943019059818540748062932376861893148824699974344355182,38182514079275919992080821021615264874848176603217241155088393128578090499045217993837398213461206222042965323119,4660951431707867745101500372414997541707202944967950170114018169624051703434692167982395451311462329855618417,141425282155735335565181479333778416734949361916938008193137597157004199268169325137417492043981549780803944505517258067233581881408920595827,1227449572301947650758430686502799624271077404759091647817421676750512225621437608846183648458221274901878,44345144914195664203880551970730048221489493896530479478311561896850290052200216286275307261855054687750882176375,1088973366649447976971429396334523350887802,350923655655844257118882007346565787003,29856964829951874227634466380623228,30411903558626062294820294077941213773673118311144130551609525532152294437610782105291466935405434820514644940602098015382942,69453588510943374045134703032250639474685754463089015950922013888436761002727776094012948469505961407,38182514090475191950877339466864049620941980921510628323751465924823190648963872925363370180118103595538714832383]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2720628163263088748450880569151413836376483303828263812313761848751347654961125081975788022211919240392189923117721785499831264890373394527189660843550607656073254330884350506031127555529884232443537313822076343522790853892359843257578433232083658744249834369731744467027503666771731853741172134752079670388216118187292669869983508641673240005208567063624641367425148663950291798712340702192929089582470783634223680682962049908067994135243733868951469740445020501529871067397106161010651751825654667970175270276566407928921461340625257833851062166181336498416789626188197454873881527532193787971599179682076624963543792760059654602360489396048378586195538376503663233037370560596521929543308166769783248554734258714895263957037800964821705625100079395060447792354133132071848047236808506525751405156008951076156571042016229878715930377442146231491398811205840402613733661829612500765734320367992107966576361468687310367257433404135701373527711834335777938884712716239789196506828401324460074495729482287846809124953949388328221019703750645655683410845616735893656958628104907019128189055743471805078123051849888823141153606236837981413157838428397358480654953686147765462866639359772678542561895969623455367010087097653753782134088672525275490279798035885822847791011713497814157732223939969886024651126352386590481218898515846737756996762503180403851311922191536761431679417287628291165426683180137499611936274040566523692094063668160815272836957182625891397372898746855648320034777690036680161090298069014401612902325714616391747435999940996828800504146374993240077524511999737789011752701673234765734067493413372104511202296174677595089321104405571477160163835937716166623449766031968362556640854070536555788728611802968421867137308128402011668256186713145155825925246740821548354461545618799436392675357768033618506850129398178983128910134922630791302096959270443063191856850996462211041416538892742919779511056515595491911247226806201894525823775064573201867853429028995868458967836445217889289474549004221918947980786081651999428844343397798850208467695522920459643225642255425024997447306091145845380731130476079272246005272485616452997588841653047428837574173664920958814502707829680886437227033608178834977983319606656079115800173116362266317165420932013949845570131272652385846178475026284876890327472762103701844784202571707724380419684732665162647277873566134362627872189272883126068553896648462723006288451529426402770569091554900892527967123321419672501716621598901702686681963170168959525787676120068110098701146821669125745812168627055093241140295083834549264614904731891333957111142113742331048039662773315029075046434240917542423156742215211028290832563274781405845633682545487495943226359867128391474011286967890111978493199106762672238260529149833815250656269674024069714650944854713984444254388983083597557304225298503841941354571035224118974082408171048850951753669101016141460266251061188)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [312791155337428336575126085809072249758413625543284557312790029149131289283198378811424354223718782645958412031078026,69453588510943374045134703032250639474685754463089015950565201965260271032463204601650574685410275093,95279745227665323105760518655348038280637051244314035721138039079030456192627315462995615938958979663277451626083279977810712689634407723007]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 37589243487439997726282310332275722471247076995010166721321024928756438980580459285374934163570946835247930906599133060511656759694206557196524021851278796968466410835973357535302224451440545594624737671419912363626499697841703052835748283654984937757055029884645632617822973335203239949110642042536254236592686644184535432030710838090570139633049748577006397728642316988127279883009633600001993936895835608944752168145977467980040539972654726407774340011272367111321549603160578274602065860256569012417784087796071606825187461648520982771490635160229167726320470006196774840877756136724014307305454393656427110429403974325064043910195420210934294801444130560127216686547602895133715752258574117822339210061369953914626608093954828322919814261570302296452167095090828392910764848372544428612204281227670295581070729359021319818987790008871183656583727704145445078082503859492024168275225047870017662649136836176199940908716750992517233110813226215436139601542084895202339039264793812372302253890210159337298345511081313631445363238917622588068597350549697141941622884096621457722747507982862964861420814468734081277006187994332852159171127339861196998236905892402584342697569855373572769526797554634652103746605965217579235660978560515502560654028123160114499077373327396023812938931368033529411117320730868281202419681772765102195927020296678759621638589969460567120043817121881684018046194693397326239985666492170842935270986157463637084091218840272025632515820645148118047901148404625343596122919843652750196595598774905638699542908742287358738663214866232824443855491128783055570437296888590705646254157150789318341121082033266923032102202949864634751078620539152727964989704005244277982022287783323444027561741637305229849177337024029660491925226582920502869330551953376793358418261283734872861036876241235787355444909277782557666506329098801913228594096529664086492472909400217801679920127730599950512093859300735858676565596041363084802528695229045081874965419329841534447849821448667951793805945491900481681558435499546429654310413526676383772559112439371676156571151849011485592758234230269103413465061080413253149796853415464850765435686852469256174859206298805346968049630325157746228309525557964872172912442931295493089850193556682883419425609023361248679970822679476730817986844120907766104554431403962888233882488456029838167489229822779065939881079446100460251436725295501146186786414281435503175948031220422909986774934466599305247738035929490352710358617191772946221084683125412153758071837605390723165046248335271616820050967751614885724412611845918442371453140244422042300023558789454467774468186578551963456678620599908403447534658827283065565008558890257884457206549)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1034939117892732829528074011687198869506802476392477959766285651161132502733605950275000053819,63734749180280083386994992372387723004044201411108227162078877918010965377000153132892233439237360143502170763324,8478221253777267287619126325423877589239924602714996728140458924105143621007021427202709610672516,4575698425240308019120021385607,38182514079275919992080821021615264874848176603217238342480937030921878087670618900568959267299111411790664282505,76360514105272211220626409297536966182860452261400322114533854223933657511275936394838203479398929668841127653771,591699292599,8478221260740521350193210043284442881443450304544321969454460300130651085067827958686887681569208,14604592798333083346346788044452281,312791155355780816750305390406527007161436729682571927185990132979157224148273283282302966401849341859830065782698426,568963797081648111225803815058273571712812767549649077064753649245073972321671338232193158317687995216338,568963797081648111225803815058273571712812767549649101015112712265262186971257970345589000666107405775315,4277164151737183451401123723460632751593624999473727873914183336442048626848011748690374578154315091411071583240746807807]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 4615027719402833098814212305778905143782686651498524683213733107078348415105779691207115434441908085919791227215191110394234838178706099891569354831057902572797913759637530401450621978282323387089894773510920104800235853096090823726000674289596338475213093291339998483072159055301244334842889221436462513770124679268590484761804271742297303561962272494618652756855241209464268006256849162097156965911175845526965433075918612480196362925891042884138550788834682133996500332004182689699151617704149214141785008666048862573740125092068312758521845742111769337443226665664104678704370187159220067762129095408306174222123542340513993837504633423882627100493631480428435786305252041927392806023022624783578184894313019891377657316821549180739983952888146906966620242106725259617389392032587275328408942480777404886066761119555182645409170159704536927434883903340371283269397092567781395286770102704377376903167347838929565485942620606455781433067912529046044090091006988374825106959838682892925658163273248745674455273842425422156516691383712952994855177172728973796439080443247199757915993888480337703233466110549588709633118603515755692847671598186896581696177695998144928720305848440731102262002622459991411455780951534542317192612248700290831820696431491180284314746884503376924315027301018435899842314420556056566229544192221675052429435666005962966725941993926929989667739358867816187461761267659839990001096907881422040762207573993159394988166271407992440792399964451599262089151595067914123511339341028801429704823251902753677027180069975331787534599850503232542935551751361964395984049415809013949118501199370247222867454447842053187712396901366873987700767739564392872293133227119250100676743528398439486809684407219194775258364584741276040493461935981991115105352777430949165294634750261132031533010919224820938863396500040931696952254490507198603911226500930357237661120122298151736445870155702597814644101754429549700994941624929829349606975800768361580536226758759165133564169772848793181636230561286204474891937162724055756078525909087852924345444029933409612612049692906106249726730224019752462297046024029695207342635292800407890089618665773927058199594460444170244416765216245486085031149344121162392241997376557956157895252172215037060284620023542281075352335192536662724069779902607244324145839421500137727029070249240171740662584946889671223889769478998356032978187346751482525372678099093860665733306089729140725811292474409511795962938779926073363977040041967053857046794965098487207459468796331894601840857708820445068667127304282618234345054106219518539688192642528928154547051176963462269527476209428823246341779739210450028038708914966707866439120521499473426983871908914751420544129216341473810920204705803992915571270590348473061254274796855673889051491917511903818642331677485565633992816766452284547605)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [8478221253777267206099686250958942945492457859957948850878182375983736385814194345670746736538127,568963797081648111225439564640981910120139139347612511417736859487640486775994587078657526119225486324244,1034939117892732813243817557272740045661268557841676030513811097961960439990127396770428334625,100895417901880646188587837834477062882409105715961972707092018999279121642794450525469084577184199202,69453588510943372952316751291828522631635861715700113778718209149296128055714134440608525045171597861,1802583365057166528735990624806,46299132343063493449484603308764368860728925766272568016694993878699082614243615268485844020560176822679045780007,3288105365504759704776342024744,379282492154376138338177870305397709707091359877304877192765389854302884775910926179705945398253918264542484041413162,46299132343063493449484603308764368860728925766272568016694993878699082614246273724447698455659946923677876073003,25453217183569095272581964706134573366644673905581109690065994331639392109232449453417642605429478210221713431217858158899757,31072737647331994195167918282727765213368370654249802981564979124250722902881941604802249165935790984460747622329435625206318,3328994274626743032189908433745941566502894787194464515680949529628040740460197332763255178531717525449187451023533388336,5229161496000262736144474485299,8478221264718864407859974964393635933879664085484640874978360522214206423661886571751504034771511,8478221253777267406190225704435661702976613251611414369894371063310912107075737139404019746320954,4892646137836059539611004154429,8478221264718500142614058212239033258341075408014550224236650834810376976532023675184652893663806,8478221253777267465503819784459133144766509538143119438272913456571321190778389997839323645456960,1426831177462658728200181497378235169093653699365676936994594222677114099734440233701323619690737837758948611077121013999968409202083053940355653,9926830973802111150368826638936213757926213670650350836205942226337670869408908003558922727854724494722708038,620620080775840645785035250080101052639370874336234249101306892979302433956281032009905905493081365735921113364542023,2562385146778979052109177515022519645983123976874588997844147100919832831382129034334524972827665992244305596316869833288,68544527687098608882681550776260309084681248389605333868617208324177419845135019773532509534416868766219979829834,68544527687098608882681550775531808250096599988010535854425644266560301723235728995708405196040153882117131055692,8367251914929029404624212680341624450695526348835253646866418777688943672189402854625389650722189062483063376,69453588510943375077177558359990989057141327808914556869339010260367283472194652229228811044733956689,8807608129509460633406829898944585637455217572644414731064757704333885818296606827291889427865933180511040085,7780116269235571097651840527715120230090304995063052290174732185091545877404235561013064225044441130218926679,9247959863779554453275140339871264438648623702580020677882968128492806741583558574587496510077463464922690136,38483182627595184003739785897398352926359905619829911935533544421805259901171081769524617728424128356276917875290,72151925796941501508868749539086057897256160316134052307453293896255133325718848134446709260694240246222377038430,9247955383469784236639184274542982022390287250624124143507995441005624476384951651158359689036053541457867361,8477339848496385955041232835304657834585195334907202508386774211539023484534647940713317330520503623046247012,124955175874485820184902805747379889260643813707610897819586591595056237813987242202303434271624376933,11330096293705026225103510946061609140641837673,4660951431707867745096029270379570258394511662526820754381391003793284964552834345558361165671143208212607595,29208918073457818911096138540266093,208410738986832683351008372832504595997409643231523402864934568929315463951647343006416662964803320198130299756335751731233016659908029952633,38182514079275920993422528302700871909552460869792663529456650539688218340805259304577718791427608781564567204474,2562385147831089426494217520179154661059477304994411495684221415749561707682063676476102970245551437524759547508751970946,224765147424868626552272622067589284825896980649465341833088455150557731922553417876909571849623572598129349517713457829371818628,6975355144749527769693263570709352107107336147776348001155627890493518783872373515367465070938004707989009452221886866861392239402146351494376029623682450174600,58754782876133629079013097143631176141576947254976679690386999193654080146,1034939117892732813243817557272740045661268557841676030513811097961960439990127396770428334740,2528961805425356484154414609530014452570748642666363443350542383722421146022865617543792123661270276242471343463612547712496930239133,164841634408515398904063442521391149831,69453588510943373559467479975818371744820277757206287365198881331340973848275631520572179853667840983,568963797081648111225378826582659257398360979174475791865534173028442393946322392849868525891534769468387,15502017660865702173862859994356399111135019428238154918762468948335134767820879565470343483516481982018870059476411854113049135638768660056723286343261382901664941877420718957202518422527]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 111040537165411775890272695337312677206194293386790762557740731675308461741493559457022903771982943856157771156624961647960691449203887143049829645693695360172692875621845085836334207803234589657450110941904444126870850416027051990018027084481973694296918227413807278893728968285344497764301762542981600407459660038732592739722954977067927690680143033038357692588703581051756789137021454255760006928929677534776995230472208449956093846619601726796968813904800592915791012288473667125211306617963431900882264100317502306733545588221406171747481104374217765849419149484334721993981679119259253445719929199984559445758917332516583522320543984853064558123652351473253314533606095524757778977383984525824310496485081283319199873663371725688182682263223194850631770619538610078288731732478070521050513802825469109082839943480383821190986965440150731715760866698735682865849446967567836023266553500950820355767805092789371394335662311959452218731429273335158813089538041323822789393222830943446104508895998674735506666906073570334967626793829496329613844687013698917142498574489744532873556215695894940102162834692239097258821073096003589088121206512520114673188239713174394323162391084491476738323644404906121305860023198508098107996830433768643645808607478106243836823304989903717110094719940385794103103472879748473502860250114792919814077712696215430152946405336012468058989722232253648480071082091004185214823363455581854282702472962397531082567166530383221391118471975402038388072482519305767050290231163077897239400621654184839703012940573181656147374848805981435899634817831556647434658163246365092851525544853619853627387847973556652140427418479139887190742288208757037700893931050601737811307413315938632960358033506182126152576046723490672410777296312663839136946967828041416803109301586635130654345312316482997616501796759270430301812571852037590702548230711757848948505521571656570055988469579273230988013902702293837230110734299623408734013319945163391074340705206297739872467273516079849255891045131153450276868436914717337649358462410233828393880091470893899462661067909216143824889534524740737255215120690762049810709801820480235060903727884343462739503927685565407796671548648286975455072831704846010302672800885894932808628723620988259986702856456835916880783448035015785652418209914380476792096648419484634508062573244821913953323905577126931173775836073420738031947570708418763999625648279358234371719265910788779131385872751465147510524273657527128026464008828657279976127589820469499321642028364639323815086910025443367133384939224104907890026903466088071755023023439204481637228788637275441956878015502257222948499943565599554587616436422654540732270573371238693885242568717124164599163785589299771947804752901449600270623166029335903163826761760786953340521402495908297101835841286195835759971892898458314417715652857566765124829654356006274326260621053789479478693011579844794367929976749780791855081459206172477768059100175950622666960962660580144842743367244976778019284657820479383303327578146550340286160130182471848200139367447674938210258619366025023987060)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [69453588510943372952316751291828522631635861715634258148181903346050366545415087543645595659541788062,4660951431434461404503623396178971483678492845355012473829234381031651734974335979999658668691631785612785096,29750867857243202326857776866104182913894761872993339338835953502034061088590046438472064886233696641500016284244546244687337,312791155722740595308082649997413888129415948013375297819554722335718251836778332984964173274326700920098825443587583]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 10963335654190811422195062104057356311521556352015550835052626188921289913038410908079737063952286714707331924666538523916663871176509656973563768936460917234678954967150959633437569473719854180527676554034406386852038602419409390989553578394723244006354380959746980542392893911983643885608716950767369588932117620149917611317452225251373059187014633723433767153736191917899203152760964366459520771068968045135577311696721109946785091759085163761205800731894537092449475878758656731455317449085806936579048666901162909139476965493817747627518273243668726775507846900495770415843668705532694783015096247541409779206320503999348530116161126785098630371469594192441355159493188962312901508154784061800291440340667296860988070935633360005998892201356750077220446310381890689871391826127241023570687080289748326548949856828794030210337603308721362225983576845486961718582716256248459911286576513967280907469834806517026556365537072767660759788019641099095892702836944488780024234600620457917062106034478457051779423945227629453604687983256805043183448970060016948081831433448885904118065019148774730899927142947497375115877310015623709926039028374393036332095719796697527173898788505900844134485056256107752604328572846454956620678617373146359649827499853823831775838275952993763252064110922520517299477626952013215507973544524351805395390758249369130753326789104698085500162363722833307243021837247363325583179470075744750889491793985390884476310200419875334947943991723761237814360597715735871659587536995509296307253710168416538945942131038819609848433375288526553167402062635881075209012197746947755138340297600344578244321304858256645494198711838264329907154316182084095242844606031441842009346623431584323980749060130141692488437499083018607427201544117165560952975140373528622175761354143058727581447433203533178150493607821470826402204062645988542128203581156443657462494402388982179421413792947796417106707862020505236799766225219818447251563062826496566135639291300202968807300743168342302439178292610603126136163850388864307322573303052929183494405491106164679334192374690490911957322510239692725113718722430012864952899023635328569464020982477332721844843117349082518911490559587057887589539061990792375870865701090351577138651512405711998605253018378017749396473117174802668174679744860877855242801631051429398218006693258302498381739333043961718880654724602146505711200441102354775950682568964224166518256129855280174940742445605355606049382308490473437274586771973902161694843346760594709363606554769801435551723464037788280523344860072275704265833120271082829201890494994405758758823765137088080599369827849979403537487968516558387733802592115262951854829919427608203092872444260410978206528)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [126335341539640235991676947909270025105135322002086925214347220016503763812544463994205989]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 294 s19 13824 (Replay.Compact.unpack 294 13824 18584658016509151811734041625789878559279920391386358795007976676776348162838597919765497921965259594217874673519658914879326645869627260344232246603309523584400084625735776150485228895721583618196311243967244868211923627462468103977539631807862823814695900490089444099352788897145574158624702049888510603693085200876524537365188836972349361423244235180273195002289169520499464363378798258889270329045960139820837392057994141291704398253742010133471272730828990471649643083597555447355808390012749133379922700320221755163166708907680381630204207514736893736651259695641909623453602520390776905757445950883278513536160695230511592259165416157908354490125186054724120348318722025897731586799034760365824630306736637856678972487245324249730858614993102322573850300033097533863870342842899829491134504277868117314194015159620312930660399170614758346947989293865490905805580368397600226874288241422303475452499376016505367915578381641314368602879827899874582611883805129248914388831385689577124645347772233489773169454154582114173773129289081623363180663364169573473644398827430106021666855475684621673036809737684444585222166311361849309112042024093649525285524546744607441628856223872575545719955666826878472041022702817300705982992496615899742269253197769833481257599303073072808993649636221722250447148895015408104176666471945827044344595400066459685449118130866951114460735143893269500478671209710419516667585711918783069352937532569824235350356308002814081908585459635159145602543025454049555631247985864117756229450277430378100624630553986632010766486490329223301918268329507528167769863075526534288952027160779300)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634391880183488720757381371855710418078057800215353681641480 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 14117
  rw [show get s20 14117 = 32566525367594646634391880183488720757381371855710418078057800215353681641480 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634391880183488720757381371855710418078057800215353681641480)
    (b1 : f 1 = true)
    (b8 : f 8 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = false)
    (b36 : f 36 = false)
    (b38 : f 38 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634391880183488720757381371855710418078057800215353681641480 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634391880183488720757381371855710418078057800215353681641480 : Nat).testBit z.val → z.val=3 ∨ z.val=17 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=64 ∨ z.val=72 ∨ z.val=77 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=182 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b20,b22,b32,b36,b38,b49,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4342021) (leaf 4374789))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 22541129293831)))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40134925950983) (leaf 22541129293829))) (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 653673446876986924340606976004) (leaf 18143619719177))) (.fork (.fork (leaf 57729259741193) (leaf 4227337)) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 25839664226311))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 44535522664463) (leaf 4260111)))) (.fork (.fork (.fork (leaf 4292879) (leaf 4342031)) (.fork (leaf 18143082831881) (leaf 44531361898505))) (.fork (.fork (leaf 44532435656713) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))) (.fork (.fork (leaf 4292881) (leaf 4342033)) (.fork (leaf 4374801) (leaf 46730922074117)))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452)) (.fork (leaf 4325653) (leaf 47832447000599))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 688339999733990172990103502854)) (.fork (leaf 688339999733882083300511727622) (leaf 688339998553290462583100424198))) (.fork (.fork (leaf 4325655) (leaf 84114854322197)) (.fork (leaf 48929945329673) (leaf 693273020434023940974270644232)))) (.fork (.fork (.fork (leaf 85214231765019) (leaf 85218258296859)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 18143888236565) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325661) (leaf 18144022454287)) (.fork (leaf 52229017165851) (leaf 34636696870935))) (.fork (.fork (leaf 18144022437905) (leaf 18143888220177)) (.fork (leaf 53328528744465) (leaf 713101823203226734181090525200)))) (.fork (.fork (.fork (leaf 713101823203226734181224742928) (leaf 713101823203226734181224775704)) (.fork (leaf 4227361) (leaf 4325665))) (.fork (.fork (leaf 4342049) (leaf 4374817)) (.fork (leaf 54428308889603) (leaf 54428443107331))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542))) (.fork (.fork (leaf 31339772715047) (leaf 4358439)) (.fork (leaf 57727112241161) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882))) (.fork (.fork (leaf 4358443) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4358445) (leaf 25841409253391)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823)))) (.fork (.fork (.fork (leaf 4210991) (leaf 26941189365801)) (.fork (leaf 26941189365777) (leaf 26941055115281))) (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 31339772813363) (leaf 99513654485029))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 4227381)) (.fork (leaf 4243765) (leaf 767577834835439090877182820374)))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (leaf 4210999))) (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 66524279136309) (.fork (leaf 31339772715033) (leaf 66524279136297)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 66524279021593))) (.fork (.fork (leaf 67623924949019) (leaf 33539064504365)) (.fork (leaf 33538661785629) (leaf 69823216705591)))) (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216672815)) (.fork (leaf 69823216672799) (leaf 69823216607263))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (.fork (leaf 46734143692805) (leaf 55531042086981)) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)))) (.fork (.fork (.fork (leaf 44535388905541) (leaf 51132995575877)) (.fork (leaf 4227397) (leaf 4391237))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 807196751205662003570263212038) (leaf 807196751205625974773244248070)) (.fork (leaf 44535523123271) (leaf 4260167))) (.fork (.fork (leaf 4391239) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))) (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 58829979623499) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4342091) (leaf 4391243)))) (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4342093)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 45, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391245) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 4260175)) (.fork (leaf 44535523156041) (leaf 53331750412365)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 44535523123217)) (.fork (leaf 44535388905489) (leaf 53331750395921))) (.fork (.fork (leaf 831958574674898568059919335440) (leaf 4342097)) (.fork (leaf 50033618231379) (leaf 63227757764691))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 48934106603603)) (.fork (leaf 4325715) (leaf 48933972254741))) (.fork (.fork (leaf 117103961743381) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062557165278745624596) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (leaf 66528305946709) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 66526426882121) (leaf 66526963769429)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 851768032564776548909739212824) (leaf 70926620958809)))) (.fork (.fork (.fork (leaf 4325721) (leaf 51133398212635)) (.fork (leaf 67626206978075) (leaf 67626072694811))) (.fork (.fork (leaf 67626072629275) (leaf 51133398294605)) (.fork (leaf 51132995575837) (leaf 861672762837928402911926845468))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342109) (leaf 69825498701903)) (.fork (leaf 69825498701855) (leaf 69825364451415))) (.fork (.fork (leaf 69825364451407) (leaf 69825364418639)) (.fork (leaf 69825364418591) (leaf 53332690018337)))) (.fork (.fork (.fork (leaf 4366867) (leaf 124801751228515)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 57731139264581) (leaf 881482221023039860632889884708)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358501) (leaf 57731273482279)) (.fork (leaf 56631493189671) (leaf 66527500754985))) (.fork (.fork (leaf 57731273269289) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 66527500509225)))) (.fork (.fork (.fork (leaf 59930564993069) (leaf 59930162339885)) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 69826438094895) (leaf 4334095)) (.fork (leaf 65428660183123) (leaf 67627683438675))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 64329148440629) (leaf 66528306045013))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 66528440377431) (leaf 66528440377399)))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440148023) (leaf 69826975260727))) (.fork (.fork (leaf 69826975031351) (leaf 70927023808631)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (.fork (leaf 4391289) (leaf 69827243696219)) (.fork (leaf 137997233119347) (leaf 69827243630683))) (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (.fork (leaf 4268551) (leaf 945862961526514563876414799934)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4358527)) (.fork (leaf 70927023808609) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219)))) (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4571523))) (.fork (.fork (leaf 78624276406403) (leaf 83022725570691)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 84122371432583)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 110511187370119)) (.fork (leaf 84122371432581) (leaf 110510650499205))) (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 88520954880137) (leaf 85221614641283)))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (leaf 95117487743109))) (.fork (.fork (leaf 95118293082253) (leaf 95118293049477)) (.fork (leaf 96216999387271) (leaf 113809185431687))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 123709085196433))) (.fork (.fork (leaf 4456849) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 99516339658901))) (.fork (.fork (leaf 117108525703317) (leaf 117108257235077)) (.fork (leaf 101716973527189) (leaf 100615985504407)))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (leaf 101717107744919))) (.fork (.fork (leaf 88520954912905) (leaf 88520954912793)) (.fork (leaf 84122639867929) (leaf 119307280490521))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88520954814489) (leaf 101715631349785)) (.fork (leaf 119309428007049) (leaf 101715094347801))) (.fork (.fork (leaf 119309428006937) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)))) (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352))) (.fork (.fork (leaf 106115288539289) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 1015176725534081272640691126410)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [68, 92, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [68, 92, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)))) (.fork (.fork (.fork (leaf 4571549) (leaf 122606352326811)) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (leaf 106113677910169))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123705863954585) (leaf 106113677910161)) (.fork (leaf 123705863954577) (leaf 123708011454623))) (.fork (.fork (leaf 106113677893785) (leaf 123705863938201)) (.fork (leaf 123705863938193) (leaf 123708011454621)))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (.fork (leaf 124806046703747) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 1054795642494563965795006758954) (leaf 4506027)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555179) (leaf 95119232573485)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 131404458745999) (.fork (leaf 131404458745903) (leaf 131403384741935)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297)))) (.fork (.fork (.fork (leaf 102816619602099) (leaf 101717107974323)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4473269)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830141125496230477217846)) (.fork (leaf 106115691389111) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974297) (leaf 106115288719513)) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184537)) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 103916399665325) (leaf 106115557138605))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (leaf 106115691405495))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 106115691307167)))) (.fork (.fork (.fork (leaf 141300197744825) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 119311307448517)) (.fork (leaf 4587973) (leaf 118211393167559))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 128107668906121)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)))) (.fork (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4538825) (leaf 1134023806189555049689116655690))) (.fork (.fork (leaf 4538827) (leaf 131406606491847)) (.fork (leaf 131406606491791) (.fork (leaf 1143928535577249675704961974350) (leaf 1143923699357457876775989264462)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025113807) (leaf 132507191877839)) (.fork (leaf 123709085573321) (leaf 132505178595529))) (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 123709085573265) (leaf 132505178595473)))) (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4473299)) (.fork (leaf 121510330671253) (leaf 121510330671189))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (leaf 123709890961621))) (.fork (.fork (leaf 122609976533143) (leaf 123710025179351)) (.fork (leaf 123709622509781) (leaf 123709622509769)))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 123709622493385)) (.fork (leaf 123709622493337) (leaf 119311307448473))) (.fork (.fork (leaf 123709622395033) (leaf 122610379350171)) (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 138003676356763)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139103322218715) (leaf 139103322218709)) (.fork (leaf 123709890928797) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717709) (leaf 1178595087880760525202285363292)) (.fork (leaf 141304224555229) (leaf 4424157)))) (.fork (.fork (.fork (leaf 123710025195727) (leaf 123710025162959)) (.fork (leaf 123710025162911) (leaf 123710025097375))) (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)) (.fork (leaf 4456927) (leaf 4489695))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587999) (leaf 123710025179297)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (leaf 4522465))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 129207986053219) (leaf 1193447346517305449837751713954)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4506083))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (leaf 128108474425509)))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 132506789404873)) (.fork (leaf 132506789388489) (leaf 136905372803273))) (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 4424169)) (.fork (leaf 4473321) (leaf 4506089))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588009) (leaf 138004750229731)) (.fork (leaf 138004481728683) (leaf 132507057873069))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507192090831) (leaf 132507192090799)))) (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4588015) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (leaf 4555249)))) (.fork (.fork (.fork (leaf 4588017) (leaf 138005152948451)) (.fork (leaf 138005018599603) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 139104664461525))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 1238015001726190974494014079092) (leaf 4522485))) (.fork (.fork (leaf 4497955) (leaf 139105067229371)) (.fork (leaf 139105067229307) (leaf 139105067163771)))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4522493)) (.fork (leaf 4555261) (.fork (leaf 4588029) (leaf 4432411)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686305)) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (.fork (leaf 141303956250849) (leaf 141303419248833)) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (leaf 1351717))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1450033))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1613893)))) (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1679437))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1892455))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 2007157)))) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2105473) (leaf 137998441078801))) (.fork (.fork (leaf 99516070404121) (leaf 137998977949721)) (.fork (leaf 138000454344751) (.fork (leaf 100617461096501) (leaf 138000856997941)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),(uniqueC h sub rfl (by decide) 11 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138000991215671) (leaf 138003138699351)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1138755) (leaf 13422362635))) (.fork (.fork (leaf 13422911560) (leaf 13825564750)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 9866182672)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 0 61 0 (by decide)),⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (.fork (leaf 109960827043856) (leaf 113259361976336)) (.fork (leaf 116557896908816) (leaf 117657408552976))) (.fork (.fork (leaf 138548129792016) (leaf 11678146606)) (.fork (leaf 12080799796) (leaf 12215017526))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12886106176) (leaf 13422977096)) (.fork (leaf 13825630286) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 16912638076)) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12885426211) (leaf 12886237248))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13825761358) (leaf 14228414548)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩,⟨(jointC h 16 1 35 0 (by decide)),⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 138550143057966))) (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 12080144436) (leaf 13087703092))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩,⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 12214362166) (leaf 109963377180726)))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (leaf 138550679928886))) (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩,⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩,⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117660629778496) (leaf 138551351017536)) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (.fork (leaf 14362001475) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 113263120072776))) (.fork (.fork (leaf 116561655005256) (leaf 138551887888456)) (.fork (leaf 116562057658446) (leaf 138552290541646))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 138552827412566)) (.fork (leaf 2236427) (leaf 2236555))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2465803) (leaf 2531339)))) (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2727947) (leaf 2744331))) (.fork (.fork (leaf 3088395) (leaf 3137547)) (.fork (leaf 3285131) (.fork (leaf 3678347) (leaf 3940363)))))) :=
  ⟨⟨⟨⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩,⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩,⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 62 0 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940491) (leaf 4071563)) (.fork (leaf 19932512272) (leaf 20737818640))) (.fork (.fork (leaf 22348431376) (leaf 23959044112)) (.fork (leaf 25301221392) (leaf 27448705040)))) (.fork (.fork (.fork (leaf 30133059600) (leaf 32280543248)) (.fork (leaf 33354285072) (leaf 34159591440))) (.fork (.fork (leaf 2236563) (leaf 2433171)) (.fork (leaf 2482323) (.fork (leaf 2531475) (leaf 2695315)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 37 0 (by decide)),(endpointC h 7 0 49 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩,⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩,⟨(endpointC h 8 1 22 0 (by decide)),⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2728083) (leaf 3088531)) (.fork (leaf 3285139) (leaf 3350675))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (leaf 3842195)))) (.fork (.fork (.fork (leaf 3940499) (leaf 4071571)) (.fork (leaf 4169875) (leaf 2236451))) (.fork (.fork (leaf 2236579) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2531363) (leaf 2695203)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 37 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 8 1 61 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 1 19 0 (by decide)),⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695331) (leaf 2727971)) (.fork (leaf 2744355) (leaf 3088419))) (.fork (.fork (leaf 3137571) (leaf 3678371)) (.fork (leaf 3743907) (leaf 3940515)))) (.fork (.fork (.fork (leaf 4071587) (leaf 18322145326)) (.fork (leaf 19932758062) (leaf 22080241710))) (.fork (.fork (leaf 22885548078) (leaf 23019765806)) (.fork (leaf 25301467182) (leaf 26912079918))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩,⟨(endpointC h 16 0 38 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 62 0 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 41 0 (by decide)),(endpointC h 22 0 42 0 (by decide))⟩,⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 27448950830) (leaf 30133305390)) (.fork (leaf 30670176302) (leaf 32280789038))) (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 19932807220) (leaf 20335460404)))) (.fork (.fork (.fork (leaf 22080290868) (leaf 26912129076)) (.fork (leaf 30133354548) (leaf 32280838196))) (.fork (.fork (leaf 33354580020) (leaf 34159886388)) (.fork (leaf 18322210870) (.fork (leaf 19932823606) (leaf 20335476790)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩,⟨(endpointC h 26 0 7 0 (by decide)),⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738129974) (leaf 22080307254)) (.fork (leaf 22348742710) (leaf 22482960438))) (.fork (.fork (leaf 22885613622) (leaf 25301532726)) (.fork (leaf 26912145462) (leaf 32280854582)))) (.fork (.fork (.fork (leaf 33354596406) (leaf 17516986432)) (.fork (leaf 18322292800) (leaf 18859163712))) (.fork (.fork (leaf 19932905536) (leaf 20201340992)) (.fork (leaf 20335558720) (leaf 20738211904))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 25 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 37 0 (by decide)),(endpointC h 26 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 41 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 21 0 (by decide))⟩,⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20872429632) (leaf 22080389184)) (.fork (leaf 22348824640) (leaf 22483042368))) (.fork (.fork (leaf 22885695552) (leaf 23019913280)) (.fork (leaf 25301614656) (leaf 26912227392)))) (.fork (.fork (.fork (leaf 27449098304) (leaf 28791275584)) (.fork (leaf 29328146496) (leaf 30133452864))) (.fork (.fork (leaf 30670323776) (leaf 31072976960)) (.fork (leaf 32280936512) (.fork (leaf 33354678336) (leaf 34159984704)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 26 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩,⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 41 0 (by decide)),(endpointC h 31 0 42 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 21 1 (by decide))⟩,⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩,⟨(endpointC h 31 0 47 1 (by decide)),⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2433091) (leaf 2433219))) (.fork (.fork (leaf 2465859) (leaf 2482243)) (.fork (leaf 2531395) (leaf 2695235)))) (.fork (.fork (.fork (leaf 2695363) (leaf 2728003)) (.fork (leaf 2744387) (leaf 2793539))) (.fork (.fork (leaf 2809923) (leaf 3088451)) (.fork (leaf 3285059) (leaf 3350595))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 21 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩,⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678403) (leaf 3743811)) (.fork (leaf 3743939) (leaf 3940419))) (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (leaf 18322358344)))) (.fork (.fork (.fork (leaf 19932971080) (leaf 20335624264)) (.fork (leaf 20738277448) (leaf 20872495176))) (.fork (.fork (leaf 22080454728) (leaf 22348890184)) (.fork (leaf 25301680200) (.fork (leaf 26912292936) (leaf 30133518408)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 35 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩,⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 35 0 (by decide)),(endpointC h 35 0 37 0 (by decide))⟩,⟨(endpointC h 35 0 59 0 (by decide)),⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31475695688) (leaf 32281002056)) (.fork (leaf 33354743880) (leaf 34160050248))) (.fork (.fork (leaf 19933020238) (leaf 25301729358)) (.fork (leaf 30133567566) (leaf 32281051214)))) (.fork (.fork (.fork (leaf 33354793038) (leaf 34160099406)) (.fork (leaf 18322456660) (leaf 19933069396))) (.fork (.fork (leaf 22080553044) (leaf 26912391252)) (.fork (leaf 30133616724) (.fork (leaf 18322473046) (leaf 19933085782)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 41 1 (by decide)),(endpointC h 35 0 47 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩,⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 61 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322784380) (leaf 19933397116)) (.fork (leaf 20336050300) (leaf 20738703484))) (.fork (.fork (leaf 20872921212) (leaf 22080880764)) (.fork (leaf 22349316220) (leaf 23020404860)))) (.fork (.fork (.fork (leaf 25302106236) (leaf 26912718972)) (.fork (leaf 27449589884) (leaf 28925984892))) (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 31073468540) (.fork (leaf 32281428092) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩,⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 26 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩,⟨(endpointC h 61 0 37 0 (by decide)),(endpointC h 61 0 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩,⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩,⟨(endpointC h 61 0 38 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (.fork (leaf 4399639) (leaf 11545476112387)) (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4342021) (leaf 4374789))))) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 22541129293831)))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40134925950983) (leaf 22541129293829))) (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 653673446876986924340606976004) (leaf 18143619719177))) (.fork (.fork (leaf 57729259741193) (leaf 4227337)) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 25839664226311))))) (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 44535522664463) (leaf 4260111)))) (.fork (.fork (.fork (leaf 4292879) (leaf 4342031)) (.fork (leaf 18143082831881) (leaf 44531361898505))) (.fork (.fork (leaf 44532435656713) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (leaf 4227345))) (.fork (.fork (leaf 4292881) (leaf 4342033)) (.fork (leaf 4374801) (leaf 46730922074117)))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452)) (.fork (leaf 4325653) (leaf 47832447000599))))) (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 688339999733990172990103502854)) (.fork (leaf 688339999733882083300511727622) (leaf 688339998553290462583100424198))) (.fork (.fork (leaf 4325655) (leaf 84114854322197)) (.fork (leaf 48929945329673) (leaf 693273020434023940974270644232)))) (.fork (.fork (.fork (leaf 85214231765019) (leaf 85218258296859)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 18143888236565) (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325661) (leaf 18144022454287)) (.fork (leaf 52229017165851) (leaf 34636696870935))) (.fork (.fork (leaf 18144022437905) (leaf 18143888220177)) (.fork (leaf 53328528744465) (leaf 713101823203226734181090525200)))) (.fork (.fork (.fork (leaf 713101823203226734181224742928) (leaf 713101823203226734181224775704)) (.fork (leaf 4227361) (leaf 4325665))) (.fork (.fork (leaf 4342049) (leaf 4374817)) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 727958917284696619459446849542))) (.fork (.fork (leaf 31339772715047) (leaf 4358439)) (.fork (leaf 57727112241161) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882))) (.fork (.fork (leaf 4358443) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011))))) (.fork (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4358445) (leaf 25841409253391))))))) (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 747749031476021552104815771662) (leaf 69826437963823)))) (.fork (.fork (.fork (leaf 4210991) (leaf 26941189365801)) (.fork (leaf 26941189365777) (leaf 26941055115281))) (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 31339772813363) (leaf 99513654485029))))) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 4227381)) (.fork (leaf 4243765) (leaf 767577834835439090877182820374)))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)) (.fork (leaf 767577834835439091427274276902) (leaf 4210999))) (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 66524279136309) (.fork (leaf 31339772715033) (leaf 66524279136297)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 66524279021593))) (.fork (.fork (leaf 67623924949019) (leaf 33539064504365)) (.fork (leaf 33538661785629) (leaf 69823216705591)))) (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216672815)) (.fork (leaf 69823216672799) (leaf 69823216607263))) (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (.fork (leaf 46734143692805) (leaf 55531042086981)) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)))) (.fork (.fork (.fork (leaf 44535388905541) (leaf 51132995575877)) (.fork (leaf 4227397) (leaf 4391237))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))))) (.fork (.fork (.fork (.fork (.fork (leaf 807196751205662003570263212038) (leaf 807196751205625974773244248070)) (.fork (leaf 44535523123271) (leaf 4260167))) (.fork (.fork (leaf 4391239) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))) (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4391241)))))) (.fork (.fork (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 58829979623499) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4342091) (leaf 4391243)))) (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4342093)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4391245) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 4260175)) (.fork (leaf 44535523156041) (leaf 53331750412365)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 44535523123217)) (.fork (leaf 44535388905489) (leaf 53331750395921))) (.fork (.fork (leaf 831958574674898568059919335440) (leaf 4342097)) (.fork (leaf 50033618231379) (leaf 63227757764691))))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 48934106603603)) (.fork (leaf 4325715) (leaf 48933972254741))) (.fork (.fork (leaf 117103961743381) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062557165278745624596) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (leaf 66528305946709) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522710))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 66526426882121) (leaf 66526963769429))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 66526963769417))) (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 851768032564776548909739212824) (leaf 70926620958809)))) (.fork (.fork (.fork (leaf 4325721) (leaf 51133398212635)) (.fork (leaf 67626206978075) (leaf 67626072694811))) (.fork (.fork (leaf 67626072629275) (leaf 51133398294605)) (.fork (leaf 51132995575837) (leaf 861672762837928402911926845468))))) (.fork (.fork (.fork (.fork (leaf 4342109) (leaf 69825498701903)) (.fork (leaf 69825498701855) (leaf 69825364451415))) (.fork (.fork (leaf 69825364451407) (leaf 69825364418639)) (.fork (leaf 69825364418591) (leaf 53332690018337)))) (.fork (.fork (.fork (leaf 4366867) (leaf 124801751228515)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (.fork (leaf 57731139264581) (leaf 881482221023039860632889884708)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358501) (leaf 57731273482279)) (.fork (leaf 56631493189671) (leaf 66527500754985))) (.fork (.fork (leaf 57731273269289) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 66527500509225)))) (.fork (.fork (.fork (leaf 59930564993069) (leaf 59930162339885)) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 69826438094895) (leaf 4334095)) (.fork (leaf 65428660183123) (leaf 67627683438675))))) (.fork (.fork (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 64329148440629) (leaf 66528306045013))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 66528440377431) (leaf 66528440377399)))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440148023) (leaf 69826975260727))) (.fork (.fork (leaf 69826975031351) (leaf 70927023808631)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (.fork (leaf 4391289) (leaf 69827243696219)) (.fork (leaf 137997233119347) (leaf 69827243630683))) (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (.fork (leaf 4268551) (leaf 945862961526514563876414799934)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4358527)) (.fork (leaf 70927023808609) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4473219)))) (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4571523))) (.fork (.fork (leaf 78624276406403) (leaf 83022725570691)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 84122371432583))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 110511187370119)) (.fork (leaf 84122371432581) (leaf 110510650499205))) (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 88520954880137) (leaf 85221614641283)))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (leaf 95117487743109))) (.fork (.fork (leaf 95118293082253) (leaf 95118293049477)) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 123709085196433))) (.fork (.fork (leaf 4456849) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 99516339658901))) (.fork (.fork (leaf 117108525703317) (leaf 117108257235077)) (.fork (leaf 101716973527189) (leaf 100615985504407)))) (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (leaf 101717107744919))) (.fork (.fork (leaf 88520954912905) (leaf 88520954912793)) (.fork (leaf 84122639867929) (leaf 119307280490521))))) (.fork (.fork (.fork (.fork (leaf 88520954814489) (leaf 101715631349785)) (.fork (leaf 119309428007049) (leaf 101715094347801))) (.fork (.fork (leaf 119309428006937) (leaf 1010224360840251973481186525208)) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)))) (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352))) (.fork (.fork (leaf 106115288539289) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 1015176725534081272640691126410)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)))) (.fork (.fork (.fork (leaf 4571549) (leaf 122606352326811)) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (leaf 106113677910169))))) (.fork (.fork (.fork (.fork (leaf 123705863954585) (leaf 106113677910161)) (.fork (leaf 123705863954577) (leaf 123708011454623))) (.fork (.fork (leaf 106113677893785) (leaf 123705863938201)) (.fork (leaf 123705863938193) (leaf 123708011454621)))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (.fork (leaf 124806046703747) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 1054795642494563965795006758954) (leaf 4506027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555179) (leaf 95119232573485)) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 131404458745999) (.fork (leaf 131404458745903) (leaf 131403384741935)))))) (.fork (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 106114751783085)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297)))) (.fork (.fork (.fork (leaf 102816619602099) (leaf 101717107974323)) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4473269))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830141125496230477217846)) (.fork (leaf 106115691389111) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974297) (leaf 106115288719513)) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184537)) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 103916399665325) (leaf 106115557138605))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (leaf 106115691405495))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 106115691307167)))) (.fork (.fork (.fork (leaf 141300197744825) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4571585))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 119311307448517)) (.fork (leaf 4587973) (leaf 118211393167559))))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 128107668906121)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)))) (.fork (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4538825) (leaf 1134023806189555049689116655690))) (.fork (.fork (leaf 4538827) (leaf 131406606491847)) (.fork (leaf 131406606491791) (.fork (leaf 1143928535577249675704961974350) (leaf 1143923699357457876775989264462)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025113807) (leaf 132507191877839)) (.fork (leaf 123709085573321) (leaf 132505178595529))) (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 123709085573265) (leaf 132505178595473)))) (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4473299)) (.fork (leaf 121510330671253) (leaf 121510330671189))))) (.fork (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (leaf 123709890961621))) (.fork (.fork (leaf 122609976533143) (leaf 123710025179351)) (.fork (leaf 123709622509781) (leaf 123709622509769)))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 123709622493385)) (.fork (leaf 123709622493337) (leaf 119311307448473))) (.fork (.fork (leaf 123709622395033) (leaf 122610379350171)) (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 138003676356763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103322218715) (leaf 139103322218709)) (.fork (leaf 123709890928797) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717709) (leaf 1178595087880760525202285363292)) (.fork (leaf 141304224555229) (leaf 4424157)))) (.fork (.fork (.fork (leaf 123710025195727) (leaf 123710025162959)) (.fork (leaf 123710025162911) (leaf 123710025097375))) (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)) (.fork (leaf 4456927) (leaf 4489695))))) (.fork (.fork (.fork (.fork (leaf 4587999) (leaf 123710025179297)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (leaf 4522465))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 129207986053219) (leaf 1193447346517305449837751713954))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4506083))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (leaf 128108474425509)))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 132506789404873)) (.fork (leaf 132506789388489) (leaf 136905372803273))) (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 4424169)) (.fork (leaf 4473321) (leaf 4506089))))) (.fork (.fork (.fork (.fork (leaf 4588009) (leaf 138004750229731)) (.fork (leaf 138004481728683) (leaf 132507057873069))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507192090831) (leaf 132507192090799)))) (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4588015) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (leaf 4555249)))) (.fork (.fork (.fork (leaf 4588017) (leaf 138005152948451)) (.fork (leaf 138005018599603) (leaf 139104664576213))) (.fork (.fork (leaf 139104664576181) (leaf 139104933028053)) (.fork (leaf 139104933028021) (leaf 139104664461525))))) (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 1238015001726190974494014079092) (leaf 4522485))) (.fork (.fork (leaf 4497955) (leaf 139105067229371)) (.fork (leaf 139105067229307) (leaf 139105067163771)))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4522493)) (.fork (leaf 4555261) (.fork (leaf 4588029) (leaf 4432411)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686305)) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (.fork (leaf 141303956250849) (leaf 141303419248833)) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (leaf 1220629))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (leaf 1351717))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1450033))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (leaf 1613893)))) (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1679437))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1892455))) (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 2007157)))) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2105473) (leaf 137998441078801))) (.fork (.fork (leaf 99516070404121) (leaf 137998977949721)) (.fork (leaf 138000454344751) (.fork (leaf 100617461096501) (leaf 138000856997941)))))) (.fork (.fork (.fork (.fork (leaf 138000991215671) (leaf 138003138699351)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1138755) (leaf 13422362635))) (.fork (.fork (leaf 13422911560) (leaf 13825564750)) (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 9866182672)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (.fork (leaf 109960827043856) (leaf 113259361976336)) (.fork (leaf 116557896908816) (leaf 117657408552976))) (.fork (.fork (leaf 138548129792016) (leaf 11678146606)) (.fork (leaf 12080799796) (leaf 12215017526))))) (.fork (.fork (.fork (.fork (leaf 12886106176) (leaf 13422977096)) (.fork (leaf 13825630286) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 16912638076)) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12885426211) (leaf 12886237248))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13825761358) (leaf 14228414548))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 138550143057966))) (.fork (.fork (leaf 100067638165556) (leaf 105565196386356)) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (.fork (leaf 138550545711156) (leaf 105565330604086)) (.fork (leaf 12214362166) (leaf 109963377180726)))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 117659958689846) (leaf 138550679928886))) (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117660629778496) (leaf 138551351017536)) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (.fork (leaf 14362001475) (leaf 16912449603)) (.fork (leaf 16913031292) (leaf 113263120072776))) (.fork (.fork (leaf 116561655005256) (leaf 138551887888456)) (.fork (leaf 116562057658446) (leaf 138552290541646))))) (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 138552827412566)) (.fork (leaf 2236427) (leaf 2236555))) (.fork (.fork (leaf 2433035) (leaf 2433163)) (.fork (leaf 2465803) (leaf 2531339)))) (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 2727947) (leaf 2744331))) (.fork (.fork (leaf 3088395) (leaf 3137547)) (.fork (leaf 3285131) (.fork (leaf 3678347) (leaf 3940363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3940491) (leaf 4071563)) (.fork (leaf 19932512272) (leaf 20737818640))) (.fork (.fork (leaf 22348431376) (leaf 23959044112)) (.fork (leaf 25301221392) (leaf 27448705040)))) (.fork (.fork (.fork (leaf 30133059600) (leaf 32280543248)) (.fork (leaf 33354285072) (leaf 34159591440))) (.fork (.fork (leaf 2236563) (leaf 2433171)) (.fork (leaf 2482323) (.fork (leaf 2531475) (leaf 2695315)))))) (.fork (.fork (.fork (.fork (leaf 2728083) (leaf 3088531)) (.fork (leaf 3285139) (leaf 3350675))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3678355) (leaf 3842195)))) (.fork (.fork (.fork (leaf 3940499) (leaf 4071571)) (.fork (leaf 4169875) (leaf 2236451))) (.fork (.fork (leaf 2236579) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2531363) (leaf 2695203))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2695331) (leaf 2727971)) (.fork (leaf 2744355) (leaf 3088419))) (.fork (.fork (leaf 3137571) (leaf 3678371)) (.fork (leaf 3743907) (leaf 3940515)))) (.fork (.fork (.fork (leaf 4071587) (leaf 18322145326)) (.fork (leaf 19932758062) (leaf 22080241710))) (.fork (.fork (leaf 22885548078) (leaf 23019765806)) (.fork (leaf 25301467182) (leaf 26912079918))))) (.fork (.fork (.fork (.fork (leaf 27448950830) (leaf 30133305390)) (.fork (leaf 30670176302) (leaf 32280789038))) (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 19932807220) (leaf 20335460404)))) (.fork (.fork (.fork (leaf 22080290868) (leaf 26912129076)) (.fork (leaf 30133354548) (leaf 32280838196))) (.fork (.fork (leaf 33354580020) (leaf 34159886388)) (.fork (leaf 18322210870) (.fork (leaf 19932823606) (leaf 20335476790))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20738129974) (leaf 22080307254)) (.fork (leaf 22348742710) (leaf 22482960438))) (.fork (.fork (leaf 22885613622) (leaf 25301532726)) (.fork (leaf 26912145462) (leaf 32280854582)))) (.fork (.fork (.fork (leaf 33354596406) (leaf 17516986432)) (.fork (leaf 18322292800) (leaf 18859163712))) (.fork (.fork (leaf 19932905536) (leaf 20201340992)) (.fork (leaf 20335558720) (leaf 20738211904))))) (.fork (.fork (.fork (.fork (leaf 20872429632) (leaf 22080389184)) (.fork (leaf 22348824640) (leaf 22483042368))) (.fork (.fork (leaf 22885695552) (leaf 23019913280)) (.fork (leaf 25301614656) (leaf 26912227392)))) (.fork (.fork (.fork (leaf 27449098304) (leaf 28791275584)) (.fork (leaf 29328146496) (leaf 30133452864))) (.fork (.fork (leaf 30670323776) (leaf 31072976960)) (.fork (leaf 32280936512) (.fork (leaf 33354678336) (leaf 34159984704)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2236483) (leaf 2236611)) (.fork (leaf 2433091) (leaf 2433219))) (.fork (.fork (leaf 2465859) (leaf 2482243)) (.fork (leaf 2531395) (leaf 2695235)))) (.fork (.fork (.fork (leaf 2695363) (leaf 2728003)) (.fork (leaf 2744387) (leaf 2793539))) (.fork (.fork (leaf 2809923) (leaf 3088451)) (.fork (leaf 3285059) (leaf 3350595))))) (.fork (.fork (.fork (.fork (leaf 3678403) (leaf 3743811)) (.fork (leaf 3743939) (leaf 3940419))) (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (leaf 18322358344)))) (.fork (.fork (.fork (leaf 19932971080) (leaf 20335624264)) (.fork (leaf 20738277448) (leaf 20872495176))) (.fork (.fork (leaf 22080454728) (leaf 22348890184)) (.fork (leaf 25301680200) (.fork (leaf 26912292936) (leaf 30133518408))))))) (.fork (.fork (.fork (.fork (.fork (leaf 31475695688) (leaf 32281002056)) (.fork (leaf 33354743880) (leaf 34160050248))) (.fork (.fork (leaf 19933020238) (leaf 25301729358)) (.fork (leaf 30133567566) (leaf 32281051214)))) (.fork (.fork (.fork (leaf 33354793038) (leaf 34160099406)) (.fork (leaf 18322456660) (leaf 19933069396))) (.fork (.fork (leaf 22080553044) (leaf 26912391252)) (.fork (leaf 30133616724) (.fork (leaf 18322473046) (leaf 19933085782)))))) (.fork (.fork (.fork (.fork (leaf 18322784380) (leaf 19933397116)) (.fork (leaf 20336050300) (leaf 20738703484))) (.fork (.fork (leaf 20872921212) (leaf 22080880764)) (.fork (leaf 22349316220) (leaf 23020404860)))) (.fork (.fork (.fork (leaf 25302106236) (leaf 26912718972)) (.fork (leaf 27449589884) (leaf 28925984892))) (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 31073468540) (.fork (leaf 32281428092) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,297767599082865471574570125482344321047,249914984625695158228834904699001540633,15659842670925289361162544214577179,337644682622688423273183280481670402076,337644439144631823594504201035474407454,26611551472501694385986224773140513,170161711646017024453073155569078505506,297767599082865471574570125480465272867,200727545178449032575217684647669960742,20771574467875787060727238515757096,180786690887054981592196098807461842985,42512821916204311943080085215842351,180786690887057399296261342489443831857,32886730854116157514563312765433374896712696565813,297767599241321796603098800669432221751,25151990491887668129870123727786042,329669314529127012267222960764056244283,40161567950068951842328705229721662,249914984625695158228618696732784169023,2177945403340812686520137377560824216293443,22068687851214777970012097658523729,204715716399240931661029344854877540435,43567269502090665129625028923592789,206045106198743160584691743550461382743,196739373710084838569004015051107209308,4753999269073820604872522731613,139864739934,271180767299607057586199107654264819808,140940972129,110339657827,297766625527204496884829708158133866596,41216362200273177183272971102195815,337644682622678749505226878858565652585,24989711405599679413259709092335723,2951377208353343733151826251884,149531234413,129667010670,146314006639,139865002096,149533528177,310729505017195720301613170,129667797108,3288099320137791868688260272245,329669314647975301553575518833496035446,3288099321908733349556975439991,30506011848043778176203174583111801,3268289863133344097525284802682,303083537579696611855188474320744878203,6154882267793533346930356730734165266135311712500276596885,2206991148294064896001969964121238533673771585601999573142,162180745131974368052331511499049046171,149555675439298849851621154694898651322,39674790119581311752153971198857413,168166896007538530054252413313636372785,3343429998525030743582257688491123054010674440496780031271242105655603,170160738040838446568459869802175402292,160191122384636960750403366699757211959,19229546761166655046053559698624826,200727545010068634460472869235045372219,1644360053834124851057981014944967000494396,196739374185455023761037313553412002125,396611798768247830663339470162320871053416199693340655628374544719,24016036828635119678110564402598225,20528264717921630841987060077302103,35568511503118679150936,2177964678688214697677821434983189379027289,149555675062923970888701316846254199135,265862476172014914599720371987679809888,26936109646286007343011323707789665,875470296023690601510200566946201647216460725779438018569559478627,43162096766047774152942870219264356,2896553964591018391556215411051490582794597,26616167224841601810572133277459018110559707004275212608169219908969435505,6204263384640956232564424377191396029038621053776572977528,3249043846670885620665357375488732737961420945496457321339889126216087,2436499344496882689379034403249,8277931727444962488522856472930754294706816289813170304076741280284537397016651929285674136277503]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4522147806619189051656743376817366155285775045047235004963912191012128563264740229155415483216973409002883080593528224943956597737052214132463379245024278577531842150960581240760961832999892880861374048281642157929903269152409221340039922770576557805282932771995482140334408991721084100077713693238232287579005545880426229656098905065612683534027894778312206485427427662512135522640471979038657674921761046665965534268109596752619845935461095184167970755400609297076072829489546491923619352105592925954842147746278210351994572304481571224490996541097956503079159527237713640501564316742783212050339217164316847074068413899310456826486005118634599502811888120227422084878347817879157557962930997301585497971476260281935034241707877632515509343474322620455921389474175868497174090082130655603402681561785972809119995062547805751430818245424746582403610402475005711964273456465584577624613052780591175947010533781451380681936714651227527288709368052095005886978434100563329453599035556281269257289000177432965992866766216264866922276356667927208831846694992861832197339314101205292629997349566456903357460245238148368140668527105920685355024320932757901568324797802152121366714341511458153043006888304674254401740354651710236808795128065276524888252040466520061395005517511825557874269395390264082609497966374665048084289869000743974593334233391219541850686957770038948883196168259916656934100174152036926404118995169740880745304037652337928509464709052658010986503358466236167983121534659831285995914455483217358823293247376904783403847222229128993086796424899322479371384967054832389000717895143958542259933461490879158536996735999347394083261445001084643469077065209673990657958701060961588263211595369178922663340012293567899564691593108548890548246089632066821727805406431922522030052215024140072902382701635285680535610725856515122322689898015470310011340099404726816897782572871992789139203430088749742610718756938762759398701162118574282259916292771223352189216167397371602420143785042096108602660625782081488564387192332611048489156994868794951313326560295193553376689403729756931126758483827540915466544624646951775074246887167543041190796345658524598211559081111831940417161113987547164481197317592089092411158286203228085873145129446124760603211504870341952826395789625806293515217845433482792586889555645476135116332523221780654756694804502810431960038983492056755433070031028851801810149585873124702438476979310035989270912810938962695852702538246100412268486072092713145022890766286675026476096087111816168305605823944401282198415270234191116071486608752836815717903628388878773628788652197906617655353996375486770147585922999996684331723529414190109735899154935015640027587685561333364488264820738515840137127079455730801649224396363135015811655200026103997248194665209526604212196694116343173077273841456227276238766937706242069415056923471645551687596478601368247530226673161098583098446833010859253685161732496376053975979238890981329846593159876957261770574981675260146688280101810143555274410206218612181719180665946921726080137901648555755977274363899869425854114965090045017227691386328280903776839365806798586095403155703846832930062042963780309138623045606)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [751328401830199965595201289394025873053751355124290092,43242750948432238402841872903017008,253903155380969617994779996593158066753,337644439144637868223602263186231661327,3723878398533908730527130325781,4753999269073712500876392764182,2911758290802637286683556647707,8077682947304136413746244942409086491071736161113562995984673846293735338922510139525429804176158,40242836246231324739646833957540639,36348583891762914624395108503524128,297766625527204496884829701561064100641,981963251557284166723111487219080459692611701465928610211123419935586641884134981990488511267,149533594404,4952060006904763897976056320806,22068687848796335998934887491474216,41657524977320113908159717963498964063937754141484,487103097633259052834498305780437666576614059545738941324945625909,329669314529129430118844100839923422007,4127974436773767116836230375671956404140988811537442331045844360999845724901643064,329669314529127012267078770800868201273,44542568424457712653901311507501883,200727545010123037155373195676716569404,206045106198739534249954757431967028030,2753282619418823563321563878207,38944613459447729001544549563110210,23447356888771741744569669006988101,41945152189828673927506035142103878,372204367044940739490769006057225261897,38032207387578941901826903192708270904224165781202571227204528680994493099426146155655962111853227644146620339022,2733473160643470340087429075791,218009618434841479800169116966624727891,4068688887084261224779362031347508195320114579388634362257642077987794202525995861,38944613459448024221507322953864024,30506011848043777671793419247850329,2373977959347879584934389398718513078211420,26611551472501694331934218119287645,2674044785497858175912212894559,253903155380969617994779963607809233760,148460835681,41216362196644038415060470910030690,3723869935167475475813290906470,110356576607101797108096338200095887757124739273577,24015571422417713554258430401975148,26936099741556029352577140663915376,24503042583951422942627205405414257,30506011848043777960030392468935539,8044242950789392967949965063175280416830971458973771867897991807654665182457699909953286840980343,180786690887057403723516010550748517240,4039046112239831819504702525418126394586037179723730884909084184802559887387431802,42837340469862738669863241236419455,5268800961895575607762986800000,43486615319706200879726026239841153,4061278193373396529026028154539794472893865016779533873204660040932079208278299525,4090920968218149475054462326702018577304302132853937857598761182438104969466123142,45110396607160740651623352146137993,45110475893359959425771834543510412,45434994447018386152554990564086669,138791064462,138791326607,138791981968,41944676733798531495709248820712337,139865789331,42269195287456958222492404841288596,145239282581,145239806870,4009403337394755332722493687023059986499240347239826393469439794975742680150348695,4009403337395078873476268353255902290175600063649326900514983043296534126199608216,140939400090,42593713841115384949275560861864859,142012093340,142013141917,42918232394773811676058716882441118,143087145887,143086883744,143085048737,143084983203,143085573028,143086949285,143087014822,143087539111,144158790568,144159314858,144159577003,147384472492,147385389997,147386045358,147386373039,147387093936,148457952177,148461097906,4098331661929014170807796203509732299730551695463038346651743219493819963713819571,44867086978116139380684467528078260,44867007691916920606535985130705845,149531956150,149531694007,149534315448,4127974436774090657590005041904798707817348527946942838091387609320637170950902713,150607008698,150605435835,4157617211618520062864664547834180508551425927611846315439945502505871486089466813,4157617211618843603618439214067022812227785644021346822485488750826662932138726334,41864200768830801872999792976761791,42269848960903835281478738002482112,43243404621879115461828206064210881,43567923175537542188611362084787138,127616597381139409817474135336864093123,42837994143311386508185462827783108,41863963074673623860926996015354821,43162037289307330768059620097659846,8762595218031459531729805416698823,8762664557181212124314915003831240,42269611266746657269405941041075145,127614650230198544068040666104337929162,43163225779453746131677400647472075,151543675336351048668060146665005781964,45515906152365159449172146427663309,44217990394058842542234905365320654,156864482255270293048355539223127790543,23366871025121762210432779341534160,26936753373896771997326899487871953,28291909348955150341718089847861423444957090881604208329090758153442951485619543774162,2931508511770125558515583161299,37159692081219339868212979138925524,26936753373896771997313700248064981,32291636424574613711617968346076118,2614616409171798506208734876631,2852329916837526664636671988696,3723878398533872701730916668377,3723869935610413541557664486362,2674044787859293618926168249307,4753961791930654664802058638300,4753999269073784576075503768541,4516285764802221305012859179998,4516285765982939033117443494879,4516285765982939033116906623968,3307908780684068547398021354465,3307908780684086572792720856034,3406927058127680724413459469283,2753282622960706511864854680548,216680227991626147811965585191812043749,3723878398533908756920509666278,2931567749578026538715247285223,2931509719957967308410813944808,3248480404358026903089242706921,3248480404358026903088705836010,2753243933792595895187973280747,216680227991626146631373964474400740332,3347527697054273456135469601773,3327718239459457803827758502894,4516285765982939033117445460975,4575694797429831507103957062640,4516266421989107470946063881201,215350837716757361801984392577199215602,3288099321908733349558586053619,3288099321908679299764377228276,4753999269073820613670764811253,4753999269073820613670763238390,4575714142308998702819847902199,4753999269073820613668615754744,4892646137688395506226247963641,3446574990340905884941785371642,4714380351523042100809141457915,4734189810298395324043813131260,4833217761362263787724288037885,3307908780684086572791647114238,3307908780684086572792722691071]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 246873110765624122470757974576927571694642390200576855460930004826495638275964612279237342069633927041905551048148679601918480430809286219494829362687481746140090513983525448804051453219639221800920148188732043447391610265791810965529019843201851439618545818760709217306976862473406830753593853059633015420562779073758741328723703487704162164911027237130886058241492730117152832257024469158800194480315732241243497994022055496031777688084831060364945732937126423137772799814844124533397787498574300552182034564033376602289461548399366267387134765164914327740347128504826204471354915234530041444921217815252029072006080574388781963743321223420478021147290534407519578117072190601717887288368378458615931412194913735552685206088126189228938131231119063082650479466094055877923674974836220561587308511329608327068173965212829543190946602022464143728247256701594913525368628945780212554509821964592009952307314507949451286096806210830747053539571767601024115433086180627629061742678025659833963312325844376801818839687799035596813869622652596483547111136318178796261396910940736576125507843088012154452341017767767475315581120810093181783331163040746423953546015785252721850304360565219650183144515335316954676533795124791137828234204709429370205579847420498333450164748028929805843504556907559781700198889551111472802637774595880382080849099772530934292322892408703189135399534709764316683371867146347075554891825391185794621865903230498157508699576714335812226153094827351295518615274297271064158906590383437981628036167784061437453179753476202874273394074531222480987885056945786917699503238746729086764585988492319194589524771502079510932156841671726413353161253475754076499370662396567761806303202516061005186849872897657284642837926916473978873945137147794898107628564075580508996563258418532025412658047093166154133978046420071608071018777239008393579693063191053421346129612275359229314161101574945809286321275919569993202935612470278198304614538813674561851576803047047185925178577456509984494922972251860889968672399938427533137164336294284176359685221861556603333869256184126272228151687813234542084229217886765160687475112462814778705937284301106899742294632894681600598549251636201278415722388158128417277818325551491366435883815409686430029609054764299992730492461988941946541586495522121988772155511492977115793234312903752095877026717580745726067517578520468646042116239345245318290972673550621995751325767542243882118006970972602873685001599161737622507146385709466861321627530568072468624480234306128088785503876815025229873267025221172293896510812687823534472321218769436474539899610527212222048430918122022162568902109956267239416886583058986711605238903320803988153649330844352830031499234318188299319925224586463458369182863481784318436704971107370046564744939624587480135277774987884066361498615239273577417424826115768881776334294866722719869749794589421506704779836931498153942221733761105966181541874797094368688236648079857375347378475572787639785610046316424209640441371724752894449638858802455892888472261048588017219577044315069350676452392847989121031074532115283989736056941200595840745080892007756508873119385675046814790687681008695968172986820706133578254606749361309075647292418825232009696284566243645022446009880185666533848860546106238008022848046781953740215375715093572061384408550040740976960831609573853660930802443632617000362717033313869368456082103162793888951599403313820414939018837099882618339827693833937462314159899459525521436785517122469510132989127733996341572445737095931452384873840678486222023260271236424313337254842124166752486497670260935436027196)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2931567749578026538715785073665,3248480404358026903089244673028,3248480403177309174984658392070,3248480404357900795702069695495,24014927634359034497631122274653193,24015403004544226530929624579445770,4753981135186490356633856152587,4753981135186526394226968138764,30506011848043778176238358955201549,36997502145959059064354061806736398,26611551472501989533895802172478481,35374939035030261663501614721930259,26936753373896771997313703469290517,3211666669366701461346791100682493295813825559,354244615838900883189965544579389297689,38944771949623418457329287430149147,26936753373896771997313699174061089,904041075565377933207963107295520395877349276818805797,33269990960114864460170658474209203143396514896280465425965624558172962003017989919783,91714892801540740355956259979051239932860737852459,37484250257423127868046414793085996,3479275619725248328983523385117586881175983152,38944762012251852933385782236812337,329669314529127008725412001644814013490,38944762046103104066194100110496819,337644439134734347909319220987038667828,10986125392613375762481839445478491177377764888587490825269,26611719851689850257485671195481142,272548494638794400721675334853702802027830311080717794796269402523621645838317038014338103,27098557110553816461373319267161145,4282233127266247505560042566729314347337978938,33330699362995041232080916265275104424460212228210696585506592395465365109183228449851,297767842154855975636639858414407652413,34059200197579689633675714480333924014451114792855248905976022049117454216135181636674,38944762046103104012139907586724932,1677031144686099795064038543006562897466439,981964743952085625030130826865173151955139484777378471483119190623146177901602341021942060105,26611383109028836191610010159289423,26286993318060046824709804441834576,204715715834672574343773432228915319889,265862475865002155865607695309296112722,3288235932887533044088539845715,24015403003335005581424214561461333,8141586134879372922817173994998779313848241154857617167450,3288099320875715681430851163229,43486476661956663344217073532376158,269408099156990343750078204944663368059641247310124130,353595011675925481313622101479824364643,341258444614200906683808091031364788934652587824747621,297767842749079284194486322639906280553,297767842749079285079930038177964758123,24015571422418008684149211246236780,2901980534962489597410538748409165874566257,26449272401930183902095359579624563,337644682622678750243096641806947718260,1677031148742631301095789977472634523882614,297767842154860811782766282090261517432,2853011777545171869053897302618575758234745,2931567749430542671314674816122,2931530272730134617810258924669,107672989922924603427946649144337168615704443799778809363174528,3248480404210543035688134415489,180786690857339584945564070951157765250,22068687851214777970012093631698051,110356576607101798487359663146360226311469650941061,200727545178486508242608070025156170888,329669314529127008725411999445253887113,200732819238771281090624943554426344589,329669314647975300667699457731209991310,110356576607101798487468609130603525259917163533456,11330096293040006539402480719477573655202960529,26449272401930183902095358774318226,1595459959802725429652189596414422045134519129371415700,38944762012252443247225932884710549,3248480404358008888690196354199,8044242956758061162330507044064102068641100754639606249148195088032467590987230151836013811766428,36348613544293647046386061483709599,397739251164516792961963171,26611551472501694385977413647635621,138253991962742876746046859520825103527,4068688887084261224779362031347510753126413092646339878915462147632860033912706217,225985959905795665316196373805097718957,65898438301755571353989445791369765845638318031760505515420445236566449841418978049997061771354215598,354245183993966258135752028319805183152,79197344945,180786690877151461277913056608269046968,2765985240045132897769147393483157471630521,3836087548218650282393803440915119821295817915,561514966948532825240485501317393373664088242179805253756294442498417461722823375492112092720737683480488991312352447,4157617211618614457235804990275137208483086217451905006598265564689581346705937601,297767599320549959117363138262976173251,200727545634048443732645679314963469510,297767842154853557047076794422966359239,1644360053834293268931615558167771929416909,3723877189608053087101741962447,24016086405474498940258565040116945,2700651024622568841397317967286723029669076,26936109645077081469344695127151832,24015571422416532836517127920325851,4090920968218149486575605870086277316166436551041138030468229628356727124568347869,24014917718748576448615305640973534,24014927625896258540359344638301410,180786690570086717552731123186665788643,353584951561122601090581810463697343717,30505942512518736502702754286441703,350936555684355638941192705867319153898,22554663466326436531393935880426732,27098557110553226165562959485932781,26936099727048771907200412662764783,487093656700585582887724140701718902263125542491391062947515176178,180789044280397931634582743388680099062,24502874167286566609022247913329912,24014917721167018437698118224188665,297767599241321796603224905860534768893,36348583901434320983109773805229311,33269990960114864460170660081147247402386790438242557767128227080375955785810825221377,10544455382109076673905891772342315600013887060792345629954,351586159847331051444157930458828608771,30505942510100884899502292956058885,566724052840157477584882128130020097323884176466205285494751672314268980667809762182755135675717939139846,36997502145959058920225662143010056,180786690570106061398862620982075692297,359053624936848659371365645,455767690506018993347859729,2703702151933648721566110946578,26611551472500956462171267321206035,196739779833645886687998519554443842838,2931567749135250637747737105688,34059274318993463332243098012747909973462651523830152704070640014870706619202919503129,206045106109574001498440136028421133594,271180037271510610378578591138880165148,337644439144637868223602274181347939613,297762730938118252958780025388350313760,38944762046103104012124512275961121,3549940327301408210035538684741428671813824764496065142406415349953134827788342562,22068687851210498055109441380160806,30506001937269170889537466087019815,36997412994932974555168432090944808,38944762012252443247195142530569514,26449272401929003310474641363014955,297766625527204496884829701559185052972,3723877189607710771739761481005,2931588303825807262225699214638,24015403025095965428340726094665008,40242836246231619959596413208761650,329669071140206928168818579449109288243,297767842154864438560044946779058640181,36348613544294975482225925896017207,119868560892185464023798183548082119477256707057363087824602412993331537829066489829037368,1774980624520086048980707485690487367636282,297767842749079284046912354657067078971,112497825749077833014131803464053098886557636612058702289573181,38944762031595994230822947792098622,24014927624687332720740317417149760,24015571418791378817263514471896385,200727545010068635050768679594825553218,904041075565377933208449875214025093337189220350170436,2945652335774967075503301733290441324959045,36997413005813749779671864846849351,27748455833809861944499745350948171,196734181581587359190634474882099352908,329669314529127012267511116365095769422,271180036964461581656322212317681587536,38944762012252443103079945596605777,271180036964489387983389212711083316562,329669071140206931710737561194981758294,265862475835275876673440246468148991320,11062503686205093260427672151650747025093367129,271180036974392908297564157524103140698,271180036954558061341822885191557485917,354244615838900884223001227105633670494,30506001937267399713869420776035679,153394307976346467834836815513975241674286151040104847300308944824079111953926901771122959592735642980,4753999269073820598275452966246,2024933629037386176602391616877033242045827973635497751855810848039403515492897859864690693482,204715716399240931513455381269547980142,30505942510100884917547477791118707,30506001937267399876005604162311540,30506011848043777960023795399169397,297766625527204496884775658363656607147,42269383506330724898931301593290165,2249035438235572577193904808754335072923824775447197819734944844622203870290128918932927813049,297767274722806825130981431734324696506,136649414075,23366286704125035495188702297232829,297767842749079284046912370050229867967,271180037271470711399096540311254209985,359057019408000589192336846,200727545178482882498184913062997464527,33512824571643080594035591212562143006726815751161982866122101109390325038668640982481,372869224510927030865977468956069336530,133427140051,359086538053597608091555287,200732819238884918937041060379077350875,367551906770712188408509281501363377628,108524614990502330585285732283830632303805869528550,129132172775,3453602215448626750698009014631521416620738633008326212047211688562603453821785576,21905774902143333542426947486848489,21905774882800077508576728058009066,23853123972658047252902510973785579,26773830558788354846927137632523756,71783180026113715598324720848911570413,43162017529416284924488246842463726,44867007691916920606535989697025519,367551906622095302360655764483307836912,2931508511770089520916028691953,40242806535670677038394628600501746,36348583891762914606380709994042867,5268813058533514346204580943348,5110298694438806177156432041461,5229169955971864506967905408502,5556140887739887628072771786231,5506640210835051349075116234232,5159816296010221388152397010425,5318272621038750063339484911098,5278658539781617894542712935931,2931588308253061875310080955900,40242766921589124632237455900677629,197398795728060430382278419822793561598,26611719832346299201820073306658303]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6770348614937181909393843898629241387078991636671118130411208389566485980880971153374050259288362419124464899102635350569072513763231285012125458644885132332175838545630445612735920774998275331713221392308291952775896243824066834873178449240481859926547875937169874985456905039986246640857445998853149936287390376078856773445447946432061534851697315258245514934815016942580317369349790378017643887994588834510545506227428168566060807232001560842042614990769196102295814481435450427165997774971109440327636785982045322071175420425213275632339331012743324384867478825502278840720655801309164300857389344048416943818889612081434117430674973263033953087136678354230072855673581836805045709079896925900158119717710100193208487104962615400754282043665619054248056220855211226019208168077165891064758700476292500025118731376464455079929807346347387105215239079310995617498214395428457742653699621213173169137026568046028049316308510768487827057882456682924835181643157311463906041581741808487673403006200443415130329299737014978202061947962391081470417188224049627473890863899028312224866849159304861083359887115869872078148189730529098192670340927061796323480099112548131828412372813802731143789719997902693075115749084207580776734296671628867480760349680683989452637527150445359879933310157388573270555649375518063612640869798113117820943130810322718345700256871766359428079927610338973969971963432090540679944107963316747773911806334330026654036394086272762812481892953655711873522043397463317173027558981658323609776242175726266116776304389973165401103710270959755477822990596224396924827103099086785907974679019489495716556242190178512021091965135655071224815095405975045090320717503531392374344268758936797859739576421801670224979721794286523707925986936333332395920952418896092576555350613200888366456911173648427130273465672577754134313337295218690019954943122330393079428147930969091316312312876311748048621234960211694367434602822906516010894105127049095934527292968364420266835205407341987774930324174684572888844047223946473260006628858751889689235167821224281202163619709470426578197415225913461720364319835320588995890661831678570920129406781444628841151362043532843247143584686137638153140924880504884466357891726667890786451611747413740069978308434919625599484291054013385643706775814770252223872524380563057494327778702575352341641011975789840165885873155708999686752200740956345840379420687505294243104358568371739432639234791205431307608417781222237119611201667659998984797851036853534793354969432679823676045072544255163427508874097130936701171625573313476904866534333692768545807116986918474170381238184905752783830110204726611653372418664444096883602321636944126368226627857584197674933330519306811219309603793569690804421375894219743511883076931535616423562562082648045984268323867056043203823104630566382706381169002061300270378620250865120403506532922431562887365333446114519709629908935441198427975421968707182734576587813159700204879238410946338138856329629113165011897966757932676631922293133408149436580014901363374360684224099528578122369860543618789918642014848640826120730648471699468094479448295010334439471245865472678327475547934825139376206948496577081218244948462458029054020449085085950289587336198115317685712152024370997324956780959090115666313421726477764009909634593149986981997758169466580652438949284592932039623471479300034832303461390153985774430007456437584433727570896168553642941761953815263350920530786328908989473058555870071587614912892299512488339911923552904673009164461722428570624394766762790370649825873378804316384223239640991978581449539478870488694019772304820725863769983027264324078028304841350093832134540388541032775870445059250934083814314197914466069641494896281150220940714496999965360671275733786781552177650881048842554728084736527138780872480136641461340666875504129865055115066316609929937756432717087085601962354177238380384374610329618)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [11683816870639157026141793046500864,15577564092362419610404890259658241,41657524977319446616675792362226858838780171884036,981963251557380512979798223152356209550915619462842527042700870250835531081688291675710199301,1341079759840499971006083886958106937775303147144091143,110356576607101798487359603907814437536325272081930,13731926382360396385415947527518626607452636124319827105292,48552154674371923908110,43829788191502278694415,55635704398676391728656,26773830569670458164952863059580436,43162017529416284924488251405866518,4753995642296199598409037420057,1604372926958157698836743419768482128931013011853153821,4753999269073820613670762747423,200737524589497519491404591751108171297,337644439134734347909319231982154946099,297766625527204496294479848006830003764,4753995644657599039016400852534,180786690887057399443330880924664698423,2177945404801116451703865372547618703939134,2896563935017990779398043879188531699062335,119868743173046725714049027723016624125024244951343358384450940561859490412688685244126786,264535763353474756201991309898597635651,2177945402042579981707936028535229224818245,4157617211618843603618439287623814887329566567417573907055938766398001835041658439,1481004571746467187767210688394810408146507,297767842749079285079984109962943010380,4516285767311230720409042425421,4516266421989107470929955558990,4516285765540217175348414256721,23853123972658047252902511779092056,343610791872621556206735088097146541658,353584464634741726735062828236680894048,38944762046103104012139896580642401,329669071140206931710863664183571388002,1595404420867097256681728889255074673556724579534214760,2945652335775016593104873148501437289928301,265863855375867962913309200400767260270,1617090934604280949211939098245918508553843,11062487347334487942603347811156493484757685876,26611551472500808888218682208196214,69180182227384993208304608560401794542470074201999924567831986883965847478491783276513103274638087799,38944762012252443301271327436412536,38944762012252443229207136328717945,449625587659032771870543513119071916706634969793345766218925852340489385449084,4446972005443589870698123630207,329669314529127012709926804134576002688,30506001937267399695855022266553988,30506001937269170889530869017253509,24989711411647997950219589423765128,40288013329350044784265,4068688887084355619150502473788464895251774869228693053415962140171504063142467216,38944762031595994212790944479876758,25151990502771689855203334876337816,11330145295695090796410666288185233365271647900,45600675622578395649696,30506001937267399659799836700087971,20446451664059604868956127637313188,4753999269073784573876480513702,180786690887019920234345788377034659496,271180037053621070811828468729099589290,33270079911962207119323739076830591310313616953750930480499889797174661079204237711019,225985959915699186073219292574439839407,204715715834702797636837746145348458160,555406625929409567760572181243700776638130,10005052861550576072360632763586792032583479489544934528694,227315350190595777524625569851164006071,38782482925964454350436335895680696,30505942510100884899528681235125950,149554863944829791127177689627512280775,33103031852386599208192030580414153,297767842154860811782640174700135716554,6052904638573007950995110683854729190451034396136864625793884791019218,119868560892185464023798183548082119477259630462051163203990036910639899302776308801771219,6848242816533027575343837897979105034150660520515766715980057996564180,330042799611146500409759445,348268039251119611297962568813996480214,353584464723875827563219733036420634328,253903155390880393044806541060623800026,167497332031996843532411393868174726887,5476950207681667727348360910568,4446984094996231338632289556202,45110396656728470197317215730112236,552514816676287322310940398,36348465030176330060011453984806639,11195665625187754118371030811754408379378931441,297767842471780716280275101165505484532,24015571384941308276095706829723382,4753999269073694484289868011255,1481069051069654847481852208435033685628664,2285674234008200395644752664993433646660415928024648388956442703064198178989514364810141636346,110356576607101798487468609123372257463435822110460,110356576607101797107680383093341082296983585298173,68544307488834573393613952797533370808604521750464504296690555089934337943502274474467067129823898924576060774142,6484263785247418187709782925247043281229228706897513785491542555006719,2060145019929749903983484868352,449625587659016314615430496188483979919894300573866402185969224507523487766273,5278679097571677947133996209922,250569294921735001846295281856107616003,1617136797513395282441248437478981676144388,181448059778648693757498328056246408965,181448059778641439907432735099429426950,4415972265571236923769334239126186433024464647,11196324490950294882225766679309226676273092361,329669071140206929201836254181430138634,204715715834671364975213941032007898891,106868932620058592285294506406810748115731481635416644558853900,910066066968730706679114304947423165629213724210617452757539231502,2535573241235889011043306936082,6052904638573007950995110594646301219758396608056571140552180933826323,160188688109197660201950693986595247894,38944732321035051327637748905187095,329669071140206931710287196826682005272,194748884720298308927348689736665649560902680287001,2232718759443510352013543137909162640318944339025822200472180107896321878408277117040344733471,341258444614200913996833975057638725687079334980982560,26936109643867417779956117622101794,30506001937267399713869420776036131,140912772086567409851300294349163861797,271180767438244252285369801768826574631,219335195448358231547054779306701068072,448747357353957807847528993011291561886868906918093295648085833670496973526826,3723869933543855745955119404844,10005154628833969235099930929136134378828355779910680876847,36541956938209240966662420811063165305217582470962,121319088017330268441941222807873188454673724577587,1069699889406013868998261839670,180781498580257865092398186884493481783,297766625527204496884811687158528087866,50624458370494252200019960441811276674771401877906764811474749,33103031854804450847390472539379518,2208725634660141052526170478404,13045727516671343692258841299864863217316296402305132074822,297767842471780715837319056215852980040,1034934144538937120796918702453480766352497898451146991562286912424189525871615191438618564425,58751817031893593354826244459870885736679042632264784000342768531195107147,1034939616065886894140134330464452294763924777798090777335993138338087595286693390225899263841,2047280961558766867027765756444353595348834,4753995642296361760984998614883,297767599082865471426996172890788861796,3723869935167475473622320813926,22392612131991309025996220290668391,11285489353470666835774556648649405737209960298,20446451664062114130562110789818220,24015393153007870083274670648596336,4040897443360881755720910542706,41657524960963959850114272443703956408225908234099,177735384003760520365056612203318711447033788479850412985051879288,3288099321908715335158465959802,337644439194155469795017474182196631419,26936109663210968817620531005495164,43162116570670403235581058788497278,43162116570670403235581058788661119,40242806535669791162333526314456960,272033990181696795770820481,110356576607101798487468601869817339775660774070150,503903129489024738475342421320994968579941516635735674239002400478263831205768,220665883638968400831200044745595852683,3307908780684068553995091122060,3248459852176353591022632310670,38944762046103104012137697557387154,999833005276894003836501435679253400309812356238645139,10055773132471304370878509522061157342011035886773756645360880235445368928022559794924602408326735737623189400,4753999269073784576075235334041,24015403004543045903271312713062298,14987908427791193491983169240438849715256563612,165130136331239892030767675114088874936195801794278619318976478478457184449532073808598965,4720988348180463542459812937097772671453720501023098100075372285272703203911489590458492667071232583398158405178116839354,204715715834702797046487874998929102780,2282761457321907463761060954283847889412883089448910230473446316688421262863734723,297767842471780714951893355078451468228,27423036036831769076487460338374598,196739780002063761798353350045605304264,24015571418791378817272311907096521,180786690560200124561358153000472156108,4575714142751846661379248822221,297767842154862019527850125625818879950,22068687851214777970012095779477456,8044242956757271893797539769454317119828896244111389833414457618236786768021349823792946785589201,30506001937267399875972618813478866,28502225811452361162832354720013255841776448673748,26936753373896624423361110571653078,225985959965216787201858560815813760983,27586176753566502289896292148352985,26936753373896624423361113792878555,271180767448148981820602349378037618652,12163321420428110762377733169304316075284819795064770697182,167499604147192101635728553459038296032,6277856098600407902124930306002977184795145119523102005220,3308016377443467717804030367717,329668097535028354858997881137316501478,20446580483575398091820273585264616,11240887865733440933494977788408591215358384106,40242836246230291163457577316521964,11415052637767449784406632270832108671349748464649879096635296337697279780548246355894816508844018,6179743446851824731369722953068894822367212878966929266682,175401428183101427229613827673078337083423846733821,37159692092102181001852897859115006,289786876145964189709578563828674336767]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 39087065411938808205881854765740396030157638292546402311608991165213671612124009369753161484058070016123653930574458194845081725617932879840822587128218311406915736720730773272932325129116851731008875223902970930859736085600970411212699089929592858818671815679246302739900300384810407267395769415422913743928212181233773763059483356189228244977006630804158951335982932290372531357260588960975185657959744905665770307241991562166436238343080230514175749691899472318491074079163152561266394748399742975800262870718178534001110344442624413085156913629980472408037443698468996052320319293199027548918082369984392314396921609096394378506803130679017124623599471917804037718050795097646391064075788354758003683750184945290400637831302024903073711234574948041251256945001681571759488598504980226541925159536161152677961494138420447646216636334574225145507355498594001649855524829666670532041807694479332660551819722694469040447881500509850769825326091472159087066040779491435233511955506532049250162659305109949850902250070539138009204370544718367922842850108715386176093170176965501495623393545756803515904270592046160177605492262697261346918579125837305748666605288608919576281765035977416065242109539196769747627827765015724733523835862887921002026894004176624355742504649272899786692661464537219790694860673005244344666416856803191493728173570637112683373902829581322558942023462744629107371445100849811492140323802564947182777588490832168873260889230412759089782760284606117096821533000637917653253417784253838739076224983319453162920535367542613545841428987702624935962221992328213893623163385786629897638923591348635820294879437276283515581070225439954400135597028906613061463333309591898207792098780499103907831830846818665581597046158315784781967915391874115393086381500031410139893941829487126248164446456895728870522528808771441297756117717088568606476619412263882263217289933405068152743274475935516285433458839396117622940087465794245143975763878063963986352410730817715019001684148936895483169565449691284424334244045308098716862545438314719934236047227528167875281121569247211294026220114889794774445688693993011262969850171372666441323875184663835540672121386462327894775761953400892005269994639102972959309643748386992430117803753264307664609246463641885241242398348131165046441137086209470010496415679664867816699852465186635567498385594186027849252382895420475423506364420098548548355506356366825812853042192541933700089070036191125075180489736290345898906991363881147780281591738135343118888361743355164408999814430049030877630389659218694373271204535760007616074286345675736547512061234118731367377745011906797332678767705332086066447695964468140480416912176290096672281393998693854240980731850713760324787668791794271182535842922739965915209911108789837488786831599476771569704771954192641778756353370547452113884458236954325151678218409925368833076251792891225348932631321051464402919730867161977493389037430585899729463731062449241053268434240201812492539623339422574913207937068951476544683148511871988565612171772921065828061029731656255363407754081355643328612260443517265392079703171392823665287788375402545928471164286061313278415789143827421470083913843408841187674077774722253605487545588605191283789360890923986036578824557368180861372136480208187133286169513771094343629470291831226992475205273693098417723861795596891977860159529852045621563720384555268203558043485756416798459531757343285713885166613066831143463363258555491832746286956113704555986189677619850516194196418342554705354382373804490217321620543636382436116077940744165823736395827434103373296679550751475783347721519707791091407826907402785951188694171054992144469802046675058005020878951488684684004398707438845079792033615135153503748059720482104920144906620690157812861128427948514477671136964194105805578507864227706399195771702834651611796822096889613247107303044047372783764854997385891634)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [43162166088271974506668072732366848,1484751216796856746489698829498650162331813920358537220,26611719851690145459447255248672773,11770990589345520778161374528340066532639024062190127061004,22123651522614437766670309037149204927152134190,4157617211618520062864664547834183066357724440869551832097765572150937317476178084,183441009306619299821181426521862150309,229802758305439503371934221635328448963689853556797093344244877529358422808742,353584464723875827563219691251489118375,121319354978374359577964099074269142554329829447849,8478225339785949216874777549147308722887343606792496283219135025039580458532779700564170352204234,22068856289640299525054743957772747,568964071289049055106156010861529746556152486297851433739267235467249948416791877190002756918910791031294,875470297764626492041210917309421076293001927836806702207391635967]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 14011162779093836882284779697936937867348111028294794072758654385651399098685668184069063737531573852834547749915890818018094310910949481816568576609957574434125075249213831795313905652012443877383621351634235594532996120111372543921723433331951206534860499159815142062797500413746660222312139851085107181411319767518992290467403964253079752353526719891704505994944743969623254732866982649736124526639469224426144525052142050855525349576127060757119786647550518798765265687845392491361363183228473043961958990828733833358944599929400449602409092527291628640578755341204462110223964688383063323896987177827081558242414821580287815057583761869675806554157358850831798497730339999597429393264499188779240194859969966496986203517093962254011706747728619147568652311814608268776096623401720774686872649639200193672437489030173307632191798853746619031289932564287027410529273162276323752770145699787065095442857191656916134928363068867157336257570398667298757516316406212511506441903679136208953835968846473850346691417422841668513167632726226414553114404495743236303167931624633172328969970656755589013620759356833414069406073876495606608878378996182072308097794380532970680675058206799988668590887103675854214482481041171566035771285022589900706023724499578865364808297757435271209835320536437457090852844059389756440427979684746158141996299922356051699258301221625130211991286013343698513222168033420087572335968552349162706570383889221283740601730112748470752380095181546553488279046684952682457110036529264161576075591515946707255793496241290622359978232265635037615242213752492522616592733293897245407033616979948832269599699972846046084768314404783703209775819558666266215438768651738978681598060213797911812094499365236186546097966464377016933884441232025883044410183595092061095588842145817887627156935815259148206410585479612440221993349235278571967248576328844146232570895595273505717124356248685157659030644327555746006677926054973191718973543054922352287103077107410872750362943255019455849169135229086866625338055273658844896174874785272816475581100695897644807419641389192550074545439939415748053464000457850354309853039669663619733174081711737267551187417894957778375010282148144565091124726007495829872944091463205450997770662470916900386401025136106147758063590125749751230933588088056416827933734140556239760736314710191128109293972731196804191100782025771305518368459456401947206696441031169398349802095830214586030784026100551754004412565891101820654756690467597568988276745190854697988554519368031205448196028301814622401774152199495265074150118696549998467722176195366685724396848936784256208528004074578244312093862271399703043092462607683079319994453898352507333001690941271798625539344305451866430174480544951124607386134252734371952175291384030030047676981541190112455768557741935794805607629085058)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1034939616673089504013034207003096597127251990765211557770872231886709851771575464815338035803,5268819102129108300886286178908,180786691055414826935007816193742936670,271180767448148981525418415401665829472,180786690857339584946068480707029899873,1383005125890874026729080467310815207747940216016902756,2700651024622568861949056900735418999675493,26936258217225494326579274665302631,297767842154862019527850123423037528680,153399280821164471203674283467972485648571459318873600210028101507838616956056428463955846427830655593,197402040834368852134777561208724888189,2177973983284185192088931761632634967268120,12132972043740226352335666283631421527484013359,665273642015375831913107270283499680736670802151313235461714579184258111419143621457343295883799708146480,7283140242853627747348688157372063683945348925781377653553,43832941104906599340850,5449921675389958815032174454620414974324639880057635083727536669801373846848824351382867258176292647107402638,665273642015375831913107122062387126016666998545583939334266330797698663933965762879136282063764273077179,108527246756160665574697711607736209805861191785416,2941499084779692753365495454666,2838298032892376200723150632007906394932592596120669095165121934459462341532445352230917864654841006077708197451694906771112035967159529878678867119064911589419849955253247]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1565858433747759933123401774449418135320218433656229047107914081756567751334438973700634655799170509175078824288531457895435219641774549675956591582756584592470657107410437120748691664370091896334716237007070195049148404027182357697850223526257356129640322758657072665701567247652610696334411004460210220797640151334138077893225577108782820918095478975933631707240152617884736620362695824105154693743296635784000077520057100703193145405316440006191208815278264174418960511022332654830187772762697139173937347908773145786489103592882534645726397301895153262089700833183372542849801220912144864367211634087241814342183648064425319134990996282432350526413787267147905112206103551021469822216442141016009130434251007599850638333899551248432638651453610095606891742990572267879950855810618844641437441819447478700698998437937523481528065661644246985189330434125820591238974044742274782948729148506744304747459205534845170126033128267296304286011006251962569272209636279102766918722576796593147930395430008556220096351180087283074701150450180344567008401152707486069247134204275205309093264764611513197813655979553523110404804241329276860571023061177951089079604135994580680121013960782324123037689285786093601747462754111227060349663539016323142257810844562899640970986394628110194962121571491451307238080664813360406031652712830888720643224098063509122951277297633275445670132426664566382570114497784734500739659191625539604694745777004830639831090375348148858104829471589903538366126926950399890217769693539794833928061487501269450020127916991641430188455489491321573864395931293882486649459786291207192610362684481889700829801492899384561602748173629882430135514136665211730948503751798262547705443363841128491650014826780765656917290665633396447775667574467576248167936078887912838976616650957696045779316210429584078038901423075377859937503147633582869669094965522721453264940206891647961236551347214500113503993339953288519283896090145874399711758644529192110388947840673334201579730527631856093155711196784911557529849720485267612109233860095389786612810967146339637292264402816419209473932630882289319437372110728810201024452952084824445337388743240455095802840711864457518378460905972778832385891049406527935835879053374391551879265833649342125561327276579420043834378780615455008407487917998625140310315301494358419069727790618846482782677970068394825921096535476341780890335984798782041733045441985707875076967790663934943807931855480376921385884426087785187725597614629258645006865964555668064188441482327952787124945142687970571595324283657850704412018502919338753416519081898736929412196156152999813642466727766914475742384134333498179801130300724806912728729592135012562601822961989236149815074933654178395977979378877712053948078667177463317953076919823820219529154712574716308117563493285841999685894664717300010292)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2177973983284185192088931905767614252424330,2177973983284353555562970637712553850805431,30506001937267399659755852475964683,36997502145960387247928571922226563,204715715884220399208252957143729347972,3308045391662868248526655528325,16588256289074267610618836213024642087338280062663325295355762034307333672995077460091232393371015,8578357880238647214931390148830292504964154378800289417014663058709992863513425340496422079929737,225985959965216787201858560815813270922,24989711405599531839307121832533388,1256606170942230264503772542733847486633131623843838204954297826166327563519482448967159702647464209685904,3288098111949878052395382513043,2285674234008200395644752664993433646660415928024737591937236825556764321862604958256165559700,8141604117560938647612656664960098464539896412902682369430,3367464108536527704703445376409,4660951429520617020308539858290421063817619828898165455487487998738106105283188193596509351615558800023592346,4660951429520617020308539858290421063817619828898165455472514183132969402812814847167047340647736985235070363,4660951429520617020308539858290421063817619828898165455487487998738106105283188193596509646925613359855410588,568963797548903444861882306920217415016799295519795587828062499845960217930046968391547383868619856387485,4660951429520617020308539858290421063817619828898165455472514183132969407465275131308790143765465958522658206,568963797548903444861882306920217415016799295519795587826234641495723139845968798890192569401881726655903,568963797548903444861882306920217415016799295519795587828062499845960217686687768544816188224136148000160,3046560694211244281532529152709823389032348139443309393113369255409895755107884293142063008156170381664956493166956092833,4660951429520617020308539858290421063817619828898165455487487998738106105283756120877288668263884567005470114,4660951429520617020308539858290421063817619828898165455487487998738106104618979873611521832767660455066967459,45397291991282169245668190013018598989134254149247845904728312125949498342095081405899088236256289101933204053412,568963797548903444861882306920217415016799295519795587826234641544729782370883670119887828909590860373413,568963797548903444861882306920217415016799295519795587828062499845960217848996565394043154087700204723622,568963797548903444861882306920217415016799295519795587828062499845960217848937141853715430722895444286887,69453588567981377546616492543971852419042882753881297342069658391690647242254047591790593016707784104,4660951429520617020308539858290421063817619828898165455472514183132963956300777570207619567881566372883439017,656327848222806177274153129226536182570214201165328429834425115516153465910961434384209177061873326460528088464858538,568963797548903444861882306920217415016799295519795587828062499845960217037581325703364305465717110709675,568963797548903444861882306920217415016799295519795587827697124436627492119396124165850643010180654144940,568963797548903444861882306920217415016799295519795587826234641495723139845948987011794527390925295033773,4660951429520617020308539858290421063817619828898165455472514183132969402812814847167046012446134880323083694,568963797548903444861882306920217415016799295519795587828062499845960217686658053146103989273971797368240,4660951429520617020308539858290421063817619828898165455487487998738155111261504699343813815946127741219347889,4660951429520617020308539858290421063817619828898165455472514183132969402148200849272170224355002092370369970,371894615992583530460513812586648362918987809990638353651534332935776462560092669798635564846081959617782474042613171,45397291991282169245668190013018598989134254149247845904728312125949275214855062231278755474375239195759239863732,45397291991282169245668190013018598989134254149247845904728312123757022758858707853973228225300814666276951662005,4660951429520617020308539858290421063817619828898165455484494843384852416106707047059106403991303450175577526,568963797548903444861882306920217415016799295519795587827697124436627492200515859060142879514389987302839,568963797548903444861882306920217415016799295519795587826966373617962040741423920164099021046761214025144,4660951429520617020308539858290421063817619828898165455487487998738106105283107063958094744933863011018448313,4660951429520617020308539858290421063817619828898165455487487998738155111261504719155690885660448998117449146,8478221260739914251314054831259546289601681381789642393928824690816066193753628814527338398195131,1227499331922180338292021458664951224539981181413617889453749771938573425158736674993815375415953042218428,11062503686205093290140650945922930095686753725,4660951429520617020308539858290421063817619828898165455487489461221047008971334489996333982860890180180614591,312791155594304672812638608671607554300390624233332455370434070959950557384130546125638774949366707037169113672818124,1227449572302004688763024986246765644961967165581279351990840330448849964395521753943900675066561871060429,8478221260739914251339387001050806374927081909706543988149501241187520380565697343438371334233550,94535326041817761233579389009000674506037776893424769139191545469564883923520260906202105936004556169257233931792080188917011749287189650941,69909946059440343533569576638183082469368092168940267038219775]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 40674075882040262528154182784581813222684481177276442737699290073601939862061364905717723791384748564630852160017100911696331777419878931959203959346998100842726225857056111258831505181542399162915083238472267684623723112969187788411642113909006860622394660153962934990322184276436214469371946122756904118990974317414387405923499794988320012997294146627068357329485896391138969709973758141207324710429732253759311129921268039238086546024594607527518922523875564768674831959720273366422297324897008530367154478073225604339352318462779510018057586315854804386877250043466461523665181097770132710171652343852453205002161366547072537610508344649499727440250892074096436660271724079329573779361528884510236635585254451055095362320822423952466094148618696909614933170708320488871469594572967259516351778258773228221480913800620785429950206903332549755519086285292859179882735930368297846947330509708553282404325530507842617764335509662890519769824487661924462227017437327823732213650960080658887663781376056238533764175143305021381804651683571133206116549038619377218779355192510516682605505212912425083785665502740127465259249324140783819710510635349803518819557380464620030485065610105256519867478222049950498210089552176927437183132660982842177274492949004333939269439083345516413251702089115875488656957837310779151671282192599319051775389730712573061411938474917694406964638033833087119893407599026413283776687716577482624371518987929917593610528128087338937798129310285134151814118396458790692784126906165157092751098071151146544241291229902907405296267290812794272388902945316551726348768888853989387209568011798113934264529976755232127003132144147430071059505169315212356212006757198675064605476386855269740755629773153519224104094324002330083989259444695505090999120941210266375996853957859267607168950797232760167278100041145779110369890460572471794911477926005795851668766619072784920461667682325151175955358754370490665373685546733646721967427609653410818610052296571398885626406531083019237200182582289081771171962079500981833804943873901634657543622501321780611693402051506590428715675113333667619106979113089913108635454841304646520580677702229164189242681441078243174082124705930735196738051768101196675372077770698920694370103950012039802994270887358894090955742273399061003934189068493126483131039908802588830500527828243071159360868855375702265485721390767449192831429648208453908918114381973200521818857933141223834562517423255145298763860090819597366700200390776113033902263205031084647170282116749748726513927286381192832792988715271881109715213702994907767567392196273698328066825717313914407140614295270614144537212553528665545622095867410685135107359444610303665285907346777646715207590781098212232835081420113120344266080703657515365255775549398905646373905076304635453009854481703190344676603076160228218001773820907298696491715824404765366628752717070197215793467321609665475970254906910300462903542454348847493832934498432524726169646550584)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1034939118742739422631006964012488170251900007878898186103286787047147479427164837394147024475,8478221260739914251295958562496585408359233409255041775043979644669866309781031382320783718194789,38944732301690910084259180899704423,24989444016599512308080211212934761,42837360299877385333459056964804202,568963797548903444861882306920217415016799295519795587827697124436627492200515859060143041663770466295405,1595382863628683746732840535666752228087485845148376687,38944762046103104120243892710252144,329669314529129430709013854405904572025,8578357880238647214931390148830292504964154378800289417014663058709992863513425340496422079929979,9321347339181299708066027965213390355124888323085411681058499077355896698192714888703646249615259954239872636,3308045404797508479761575779978,1137859782614904749519232413889153511822745785545970077422227642906074191936617806613493080057321225297547,1137859782614892520340727591478916969556563938963195747279827206154181367159131136465741283197946779770508,10147006840937625291182491090059607602467245618239240121670070979128674647850833315194324961987477200324107920,568963797548903444861882306920217415016799295519795587828062499845960217930046968389923908249551714230120,1075146929833914002445119207641093043779891682671727479015657043607672630181553732599685500446606694129514,225985959965216787201858580607022571372,4660951429520617020308539858290421063817619828898165455487487998738106105283756101065410270059724230094856046,14632392687034358401342551702573177327248042871078561797999838543042681539672073871215,60127351070439651250991029225071395812860605331446284165777533655900174893926066940315861225809333939399796301680,609280023460930726649170916807160815676752854087913290795018195743400525236168420807883729114526820441969,4991221952191944512710008150484261402023959380688185678192789059529947994428889184670723742711371873652940658,4991221952191944512710008150484261402023959380688185678192789059529947994428889184670723742801463660094005107,4991221952191944512710008150484261402023959380688185678192789059529947994428889184670723742711387269500084085,334955235183463706199002208409739832568875214820127679084587646776683549260610415355482033250900519288868513127702390,492563259969041623048118511413277633454476184526205968419785730842458235694588526378281526821405746427018927507873655,492563259969041623048118511413277633454476184526232934948471110767077071329552276238357183896771749533819484512558968,334955235183463706199002208409739832568875214820127679084587646776682452554475927736398817191939661122666253183459193,334955235183463706199002208409739832568875214820127679084587646776683549260610415355482033250900519288872912247955322,40888090232356409448120386768767069405380275246597617075755327975669333970361460281952207315636271999281981923195,334955235183463706199002208409739832568875214820127679084587646776683183885201082629752482329692340218113599144566652,40888090232356409448120386768767069405380275246597617075755327975669244696590635158511727572388301505814314721149,204715716399246984997026656185748168574,609280023460930726649170916812588790836976300411400018293380822772542420262255343517858916078128080199551,265865964756390814444975775839269265281,40888090232356409448120386768767069405380275246597617075755327975670136797188607384385302601494087340296197218178,329669314529125802308349581039601459075,4753995642296253656997729050500,5659071313056983831223479762338423850433010874745848779881590804543832824727745108845071722996172201711720014991908249477,993848158881901505218739533760214541955515054213406598,4460688102808745235149595802857950492928089992,981963251557284166723332491388466445291613311048753609106453620519917461871986103193890496393,5659071313056983831223479762338423850433010874745848779884881813658475236812055047210186424006137673442987174718605467530,3479275611749555806009808925782865945187950475,1484780446829603364548063131017383164029153170867789708,656327848222806177274153129226536182666556838244861478470040914855062352083986106348827826683047080683239903867281293,69453588567981377546883319132565580986924031528049491473198041575523892600609010513780559948049129360,2648463604698016819374578202661668431648409930377264734097,170097539391628649598458890182258317919737067638850968022111148206707576660981269255004050,492563259969041623048118511413277633454476184526205966774281173521252193539619343820931021838669880793439064159264660,60127351070439651250991028727748159403073963095182550512947452965400823866336900128435468329162485903692241411990,4660951429520617020308539858290421063817619828898165455487487998738155111261585928022268006606466984550965144,40888090232356409448120386768767069405380275246597617075755327975669333970361460281952207314898240084754902917019,16588317414080611819847112508097432970388924928769713985293383975338490974822743115799198990376865,568964344695389652982646557431547129566099444723568220548170672622274072914116502988550477627322685038499,153389001318360496025419942270988736866232429996541775687009159094324091521046048942302124780206694308,4852118226154824896956005021087482639704977814486716432125300764739522854931792173888422251106094601119267433477121875877,253903155390880393487528398829653041062,1047162827177569240103929191898049159735241002039508769970123955510789925889149510119189487527,135618023157807479528903316880071547623824097578735033509385774879827481810745394567990275082700300200,4660955911744632037233840598501468882403940184443608880740201484189666799010340131977241138348064025759293353,38483182627596004222761568586244569989184862911520599514445833866639794029001240850343694086919019800093981253546,568964344695389652982646557434261006725002202337737451667053918660461371905982882758510956897786707156907,4035080688742879937803966569085677140538655077562901024710508826272686796561775657432771793460935872014576996873215778732,38483182632078228237778483938394999322690274099355466319111977930965302674795346255308630420310445418998409568173,38483182632078228237778483938395043786852541228774508970370221267121918330469457861285221572022704457640191303598,38182550829014213366999733361342824082512305121133548794022449961091979839099890258589281863990162354669931831215,568964344695422252520914872904758789328964555993150353017920364050765710342159043557019527414745560883120,4660955911744632037233840598501475215004851472923680627635021670000557966790440662743785929671017407136767921,4697654129892361845431943840136107411132325530326916802931770874485600531645641404064199663771914852391559090,4697654129345215359223824290313057860007917827651054372348252143703338296309327321564262295851787028197908404,69453588567981377546764736274267456037734769007671917900096179505955664968710914538955777629768228789,38483182632078228237778483938394991911996562911118959210568937374939200065516327654312531895025068912558112612278,568964344695389652982646557433356381027835669560990803346673544380357700150782565851952694522724885831607,69453588600580915815080203153989050503311197445661969362353376900847677583252041839699341170217951160,8478221260739914251314053947836013900409516590140892022469566777074117755944149753724237751885753,4697654129345215359223824290313057859676391360192486902106560784592777570708569184032286941790713413430779834,568963797548903444863096689913310278084080763042605196557764415940996949186183724441610617657211394039739,568963797548903444863096719557894374163956697746341369264887451740444083374303323305582956287817666371516,568964344695389652982646557433356712486899968844531758880290531743207017182654668777021063451061094817725,573444107586085859280251988555462739351480863431686622960884314606253058658739256776656696626627794280382,69453655358323932248858222343712006938549589465582078770009047562920919312145450053535076987678334912,4660951429520617020308539858290421063817619828898165455472514183132969407465275131308788815437741073811742657,49455573574315353063461211985854570869486189369642481363068191210765326196774813643121604860522953768078692949961,1110982845708758872300775971913212214066590429350170166467527531662393252988300146040821598131653257043914,6037057321083417122004544178858920010533354588327467706942542460838636782702110009074070810251741632894443492,49455573574315353063461221933412065158387180591130648566084423755008088810468807049133930297245562749837937582077,736945473765065566650945275029719846820640274750152953953808900043485547352266127334902862648677996011519]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 154071992459041497502052325491598544542475756062297902086554377095333746466868810876363708781195553633891871167011400148883533384145140663092143457223331544235473217342323420339180675016299037529524498939630424767429250139725160227715561442083419099512430166406087536595503538730642988296763235930089056641321311077896175969582159787807839526882357456854535545135851438293248462871002513092338718690421767581206879691795972965493269587232878167243114659947164715520350914719360336935237640481698228294809597929993921441183565386447352335488360695934203984506404088954182883332097881056343820841768424378446393588014154483380976382814663782321048099020716077960010433339806294806145580692341774344728144133450399114642369481927649701270863731817901611888975249319990309226031101443340213793696532749176426447799306292249304181787638087260398386927618300972389968222668595172125005436025750850098286412053590358110501655702675713713135412643084514387609806850454637172071356578973558563240610541171245464144257698816890875318066631749140069819854401052438908732854674375195372072156287405024980693029351180927176357055583590040035393254274201968817619903509021300394747500936691025312580665631116906673458274368986622237892561524370512951638432969816950524543530607382810475009739118294189180854786520783489777174495959893262492694142245906215071469498751987462307358251890400403615891565272155618635709148643219997876232553210443739600459187157960429278623130316539996322757961906601180576712375626529937033774367042300156595059949103638431756268218294561207081741067001837460568820884848601554974054937370087914915233026144499968224245055123756627957677957119041238459110875550269281041248075409784209860477270118525929280134268266804093799541154525392868848112065250382499597767467586505030162208028034224354076033714452450719299806058992088832458379433055839883974470273427649343374726386508628967697185889191169148563114977217626426385058869453889814122541705922831404430397286007686513537949946497231292618185927529604802336192137081461911658046132743618209591846048663891893178876183366336409953479134462263288727034757204002474290722966825001346049726595108346354640794437504940142003789258813508196312897782704948580028997511659433445542435015238834516695974823122914563093167970639252441877058693976003557437893136025715808836777315354869162534276448376541574931411181867314070234395087612080641288159408960430301416828664590578481049084680804529221930176352560636983847023280259099561506163259478706598386179946158747020580807572836402796222909481071373490464410817984491599754591763137896956852059381370653877455007012602546293877499961016494964352102618569022206973012313401013368648405052767357161195596575414314270244450330559134882400591722494997625094497375368421927707400848572216239760192748480837024835823710821182793305194932403546111782750048011853928584184956049024829321442378379055785011175740066107206931335776458392420781372170339525441614921878735067871314045163302677609499808667313784239576896790503941065344384311419468261200456816700263879201551755058791591998303408408664458270761861524385494371479911115700525171938920549538477400919342175104104305506373341397676704946246928577)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [69453588600580915815080203152332388737268841728232804877685627288376306523063352267047062904481357828,8807603649199423508030416548943977452616061579687816147231354825278520359809721701144827206232683049365118993,334955235183463706199002208409739832568875214820127679084587646776682452554470483218528082176524247092909751511654512,43567457720965612307584063237169273,27098388713229707026021020586582139,206045106109543777319895989802288390269,8478221260739914251310435445047347769302529996859370525349152090053316488317916704223990466584706,8807603649199423508030417095430777366155711224544040715965351157731982459863031264877595385574881073662369923,69453588567981377546764731750255546672681693109638667247853319729683147018688572268583099220015292548,60127351070439651250991029225253617365048362368915043981704724166495281699655252749875487777066476522014964293767,29202527967016140127212492316232858212578657633920563092082491221786877537986930024793,312791155594311392868219118861840041056202226957798220757633820550863641602795584147452218139408311479977692062916954,492563259969041623048118507339205802298653317692345560656346127619685046529271783772525805695422602808969775456297307,329669314529125802308349574435015500124,69453588584284628125835970566154936269281839827521420447269306393031086057861482107488189894472343902,69453588584284628125835970562621242139725071168354825445783469361376118264110244191244977491887104351,38182514110632894630367558519115129354793941638333771411353501689682408455337706350794654428288452811545605415264,8478221260739914251339387663618455666821205503443106766743944676493981708922806639040696818966882,8478221260739914251339382583717464855629052833105456010157054627088681036137977459574039220691299,76360514105272211220683451775855209823452497783870203985494591048625969483395654241091861039315568943039261024612,69453588567981377546764732654549784774915186315331454011240236984037870346902553758476545945627631973,1034939118742665313883981119665059637204604070294344938662321960224200056347579420542050083174,1034939118742665313880447425535502868545437475292859101630666992430448818431336208139464843623,69453588584285623500809624724087648628576348528021211350473465733018287455244922078571321913176596840,8478221261735410656624312095868757016254495980964247337832666491670457044077273962991266142724457,1034939118864185871169959783890982973600532163648459050660119911109779856177352380980660380010,38182514110632894630367558519115129354793941638333771411353501689682408455337706350834291479726705690028428861803,38182514110632894630367558519115129354793941638333771411353501689682274629086449679862789349300122943574973194604,1137859782614904749519232413895486443842619258228299610445359245028836090311737798590325329684691878519149,138898899244981997111905223568430736044482203311275538212544505147244193573254446439694312215142310254,65538393181151110287984908979822506956674952731031238862679270956903724142131180950460952857718133444540603933039,77713237930250114461427442526423873982870401798107386047467394959165747900698557058892719720708390856111402623344,80569065710903095666541050932119707808159231777579903010247460780548914075237920926144577702744269598998235554161,79967838809712994360201343899341637529151057045059373123346394291836668564808581164617870759157768811022060200306,9853439018090896117324948448524685715077059992762455503164507888647716392168863040914607107091324420476739955,9706655106667531540581855911225352150866079833455685511245302202926953328099200013198125919692276376537244020,9633263150955849252210309642575685368760589753802300515285699360066571796064368499339885325992752354567496053,9780047062379213828953402179875018932971569913109070507204905045787334860134031527056366513391800398506991990,9486479239532484675467217105276351804549609594495530523366493674345808731994705471623404138593704310628000119,9559871195244166963838763373926018586655099674148915519326096517206190264029536985481644732293228332597748088,1034939118864185871169959783890982973600532163648459050660119911109779856177352380980660380025,4660951429520617020308539858290421063817619828898165455487487999094988818491733757447898524158065935676187002,72151925796941501976124067758873048000728660481973655942205228854062394109745418514970570564088580585815309132155,4660951429520617020308539858290421063817619828898165455487487999184235359417561080117878965293694907171578236,38182514110632894630367558519115129354793941638333771411304464829549048892950863703840839021589832137258827882877,4697654129345215359223824290268580126588241203025747176351989703009299047410804536476096452122243805778911614,4697654129345215359223824290313044288855370622068398434595325859624954721522410513067248164381282447560647039,1191613656427159821394105909754956327813134447411587433864136405300841349344471522778741959560384309469568,38182514110632894630367558519115129354793941638333771813284193140864387049492054046528798599480746961319237886337,44293312294093284673658001304950331007119327032984272570350694006097762524896036763033849456927600323847929545690039330120066,1034939118742665313880447425535502868545437475292859101630666992430448818431336208139464843651,76360514105272211220683451775855209822547872086703671208747942728245595203291982485891544132757306567977439699332,4660951431708335000429666502523782188735978599814322053717828575105022219824109521855506395787199188289298821,9780047062379213828953402179875018932971569913109070507204905045787383873422858690038570467676515892985962886,80118145535010519686786270657536155098903100728189505595022597108905452370812812326205081579557247582374799188359,9780047062379213828953402179875018932971569913109070507204905045787334860134031527056366513517909985508565384,38182514110632894630367558519115129354793941638333771411353501689682363853847309127289094527638544123244583166345,1034939118864185871169959783890982973600532163648459050660119911109779856177352380980660380042,568963797548903444863096689915119750509536579230618849776048355431646370510712906453610628735283664888203,9761699073451293256860515612712602237445197393195724258215005432224492343135561558568977837707411956036641164,1110982845708758875285018947223108396394519155575815484457945880495401911471677187550861497390348380512653,9101171472046152681887956761861159601655191141689646442084241036583568334297653647505042549747278217782337934,573444107586085859280251988557271659219346470417709677910285952605734801411002358614419160303136669802895,9706655106667531540581855911225352150866079833455685511245302202926953328099200013198125919818385963538817424,4697654129345215359223824290261169432877052966518638633311433676906689768392203540377571166745737365481955729,69453588567981377546764731749924087608382409568683133630865956880366115146585647200214170883806306706,1110982845708758872300775971906877846483476824230572847015176575918337244782513942623585874699244053569939,1034939118742724601243584587539473953165818895826692967545249585054950428856411824513553113492,1075146929833914002445119207634760663899725953234500940772994423646946927895151514253777663821173944852885,1137859782614900675447279744916981527071076710034750969265909293195609115744436871481817966385846762447254,1110982845708758872300775971913210336791584102316819984213932992311470186286659715695678593925064383635863,38182514110632894630367558519115129354793941638333771411230839186130875723891330941811094931285545758062352114072,8807608129509460690444832490096807614184290201497490681135539202730775627430818860669705612884836403069952409,2817204367983139237976994987756110509761845085425024844548721436136213687735004033661933353510382758508759888574361648807327196881306,79967838809712994360201343899341637529151057045059373123419954077798231224555959355215575773447147920556619309468,2562385146628543879675666754671338616213274377430878252243380066485971887068803695573567791015246978468811619324336906653,9321351819491236709050132401277901781356529574562591110562183174333286673985432256351096021548018049346544030,2562385146628543879675666754671338616213274377430878252243380869954994018025443103885516879810141428304153031092578918815,38182514110632894630367558519115129354793941638333771813284193139767279517920427664921577300857093593426934473120,8807608129509460690444832490096806709558593034964713934487218822356495523759063660352799054622461341248627105,4660951429520617020308539858290421063817619828898165455472517837823819271595501230224503411971772599272317346,38182514110632894630367558519115129354793941638333771411353501689317033056896675062094249126503222195935781167523,79967838809712994360201343899341637529151057045059373123419954077798231224550641388438197996611557182867308126628,69975068402118195700544879910540688140923377370070235434244158552374981489038088121460704136686150548920755236933879374839504037798386900324432528646565,80118145535010519686786270657536155110663676543562192196049916364143353525875879640440196970343914624116697702822,8478221260739914251314054941687487838250701980745736190361231930033809748479813697127725978984871,656327848222806177274153129226536182570214201165328429834424992874606021605038241437773804751358048991792209370128808,2562385146628543879675666754671338616213274377430878252243378258558072449146915474125148454094545499360022653673880527273,312791155594304672811971039388591139674471969901230255400803034612784133885494509953744121617979512657735176123687338,72151925796941501976124067759237357709906808794081148758485024512453962994499278551498591375905203356597624086955,8807603649199423508030416731121060954756506597176412916546610247322993820915724600904334091723928492574876076,72151889094241677377785173861768801340039628946199036214469266360486298698884229148997515621467718452149103993261,69453588567981377546764729940672625872157572146100335127994198796738878480522783797997275481605513646,41070684623763436712782067244114275485274231986029529300126679715226099010901305636854163547704062500403420405298851207029167,91052789640353611266256701162333485896841674006578634816777153354410205161459084820878692344758641072,69453588567981377546764729940672693275316856075386492870117396673022604745951834083689420760163656113,568963797548903444863096682495378125687868701998891896851733842271718162986653450173169976199959418085810,1959748477794682628176279365899794896010115514421233245684475304919862058010437579680344711606,38782482925964454350436335090377201,1110983392621605205557985542559934170860723535440020824998014702534020632941795073217314520457159632855539,4660951429520617020308539858290421063817619828898165455487487998738106105283188193596508023287833915312677364,319035490562844057473714137451725627893,312791155594304672811971039388591139674471969901230255401807885841880847693991818176588669740080386023658938167304694,1633829188361901232949241550159950070118063899415298410153332404924851740220990481500007932407,5649297153345994412864626760363943792549086828225154324856456026051193847441664931093429483274642205963036255950771167736,329669314529127008577261581697711350265,4660951429520617020308539858290421063817619828898165455487487998738106105283107063958093416732260906643333626,312791155594304672811971039388591139674471969901230255401807885841880117076999405310866236270829675752432562566439419,46277710831012389950732885429946043870477983411847885242073662014996948740909694962346249829437779273476945029223208156504575]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2063512442780068614428156359189437082326565492933264574610454434316549301085467760614916430188914783246643266554162379298071394335903286674547315971906450817885092520126790245261366751115506454994226948705525491891086335768281916501347598636311937847446611478921165228981927447561933546703487544204679025128193408876102731172659477594932763199550228720610671705165671716789021606422497728989392674071113535778867606201252455591593064020102272067372313847269385921339441298886260342083583123782774399369913190942051833281245418946331673096429729168962686438862609399824798825711011161645196482151928053000711914418087450732058054965422186017236978504651862718233172727069958660453433967767092705828485283928774946766445284249460742858094243113824812289150533839195289121203395655745790723511675252165965601869711074155210459256710832638086901158798697837236808712550667899623341076284732517541667109455969707396432673478060066971895582958574866119369105200485590135510532642056693544456309826527312469776362878566621806434420545688837377908446066242755897053311690126958477248929448918819028672953464255670560400084599919720806809907851031662936495534958923584145169353703059681607881182581404083241501281034363475799721414110226684065151005165694742895172509008829273162962840085639344689435718705604313224544522116887137243468711091531535596168101701814204064193288674197023793431025427794753840455587820643443394744841911197042653160983922409703130033898481186824652377430102568044601408706058581015930261545548273385510747208344443638278934392239718493823169971982853324054981117728805226568478379946070563865645170362365414212742481994273669342650389335991929433280803253525443521218956183706890363830224250126667746089413958237969267488179197298431733744571994809509366821945012457913422860928855377490776600451868985966446743879278059493947436195393139422712566622959336293338777305401613783225312947035370096786664534941798050354708979953159011888092702545062687803309872412889074113280888680296827397504708369919024851608925346079583374985128470511196933811461706869978842576220056666684490078311079801361562385217833069944587620661285583465575635703052731923534933665346463127802523241177372200662663298937132735409514096324572134812829666847258215267357073868927906131377783675589561420782929893876438526662386561253212770827158636648564399610191311420489346680256725363169853406518760987811776102233623840887207740546676451817421339586796660227762842636243355484624274835964952406601927755277825367446814360634614508474120482045045400724543806849369922718179733832114027087379531405004968685441668377160964247955256189147217533434806821838001344681569510555867187754105480028005058992215939329750823766582716713657716538887295978636189611511520268416838555586871662461716485273773521032307778875530412504145350929265753325647099254954758241922579117729914459109634987765323235415878895621033040032554385832709122201145294489936989470475632784287106819946282115131479704881787082247870972731313810511900407690263041295479212966392911865688027625234513668335678594873524839448015784654757167972551392143751481960311237730711702472310526532865120355358478966041794632888936574270886473643332041355506897701850538928764779854828797940728675630589691505734290940177506499466940518847929575571444)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [69453588567981377546764731750145118731133044089039711154056887322443929275133846083700498832434504243,38182514110632894630367558519115129354793941638333771411353501688586237625849131613929605520933877449992758731317,69453588567981377546764731749924020205223125639396975888742759004082388881156596914522025605248164406,200732819238884918937041060379882660407,27748455837439738582453207720731234,312791155594304672811971039388591139674471969901230255401807885838886961589919463548648421360261080257893760353018467,568963797548903444861882306920217415016799295519795587828062499845960217848937141853715268573514965295717,26940593113349258951170224469090091211623704105171890564101681787498521988718211201570198260661008306457342565655248141132417,1622034989459501944395397028974372808169870353448380484869091449258993438671185503684190444790691993237765155944803337592638600699628348227297928,69453588567981377546764731749924020205223125639396975888742759004082388881156596914522025605248164505,289791500505637215537536064767609184925,555406625929409564133794722399813252522655,10055674527106501331288239789383280431431566281351568507317577675080147774520071443580370042387437796793295520,568963797548903444861882306920217415016799295519795587828062499889525002257291718438464175312263908008609,38182514110632894630367558519115225697431021171382407027152840594914202884125158460770084378736342012175210095303,38182514110632894630510161482460890979443645387885070432063289386713550873393735603198635344300916936077629039304,4660951429520617020325947264367912043132079393295475670884784675623850992090787645166867159255141782260916937,38182514110632894630510161482460890979443645414851599117443214005549185837143595678855710710304023736634633724618,38182514110632894630367558519115225697431021171382407027152840593817496749637539377554025417878175809915265852107,38182514110632894630367558519115225697431021171382407027152840594914202884125158460770084378736342016574330348236,69453588567981377546616492543972027665278840088617302221160281249136275164643664285050944649684951757,315254232085266466592862830971086898489776267239285912603581677924887160461290823950928960720510395978290665797821134,4660951429520617020308539858290432824393435201584766482806743236639261166356498136135151754218416902057861839,568963797548903444861882306920218850633964258005952939795745024003816060346242310363371143738379710079696,38182514110632894630367558519115225697431021171382407027152840594548827474792432731219163170557271257261226959569,568963797548903444861882306920218850633964258005952939795745024003816060346242310363371233830166151144146,312791155594304672813139230635638255266515563918960088211046014410686272507336952424914111652786799618411230442660563,4660951429520617020326444587567266549537282326524582427195740119906278371935324895910919183533838670476976852,4660951429520617020308539858290432824393435201584766482806743236549987395531374695655408506247923434390659797,568963797548903444861882306920218850633964258005952939795745024003816060346242310363371143753775557223126,69453588567981377546616497971947187888725163575344800583787310391031301251566374260237908250944709335,4660951429520617020325947446589464230889116876865234446565908844635574180101945829562566918097588793852928728,4660951429520617020308539858290432824393435201584766482806743237442087993503600569230437612033757916273156825,568963797548903444861882306920217415016799295519795587826234775370979044226147335260545366877273088697050,4660951429520617020325449941131502256489843129561822840804094176272823402923975764773970512407106074706027227,4660951429520617020308539858290432824393435201584766482806743236639261166356498136135151016186502374978855644,38182514110632894630510161482460890979443645387883424927505968180671395904211178252693652608435283356214280430301,38182514110632894630367558519115225697431021171382407027152840593817496744193021506819010002464146053413594047198,4660951429520617020325947446589464230889116862055291598075295270730656721276597204793418416397724397428908768,8478221260739914251325813198233003621882410115686328871880393765420301148962986684158736441910039,4660951429520617020308539858290421063817619828898165455487487999228793289683404462299324214737859181187015449,568963797548903444861882306920217415016799295519795587826234641544729782370824246579559943410801468089118,568963797548903444861882306920217415016799295519795587826235087624977938427185208767639576656710522217290,573444107586085859280251988563604039166915359138865502310690695764336787423670006010612689073847977222988,36997502142332281569483576286913375,4660951429520617020308539858290421063817619828898165455484494843384901422085104781484865058982211634971386730,38182514110632894630367558519115129354793941638333771411353501689682631479125903968611601107279013153372310184811,4697654129345215395891468453364345234480784445894149356160359022245030223088455684659669425037082680254112623,360147591223109719953440526943337075320310445571835470739060619135598341305703053982800667249845280727750613177666848922236199792,160190797707605215301508561628316050291,5366550819054951217551519000358147642481094322693131342856616185054027836928223195378058728280011315137174511212554199925,38182514110632894630510169937138131493480969576856580892841803220305173990093311984152880770135283009606861824887,573444107586085864751232799886683426064447465974808580423355442750200450654591881552224138010976384557944,4697654129345215395893955191333766281577697355089498956530093251379965573766318857618579309081965150481785721,4697654129345215404044088389617349773220101637719598884096368650646899967180642510943677146123362108717507450,4697654129345215395893955191333765376952000188556722209881772871005685470094563657301672750819590088660460411,4697654129345215395893955191333759948866290721901494259750159229649444122463274317868258047184266102965379964,568963797815958866833167805885281412801698644116220517648988554382075266959695389943620165972377265611645,573444107586085863756586327067106276533085954345037491936082544757747760047732644552634839699892281123710,4697654129345215404044088389617343440840221471990161657558125988026939241478356108725331238286736675968230271,591068576128544784188575245221981600208728822921924148407629879068494642866974818207481643369957744180598467264095104,573444107586085860275020115341091072169609250535344795602545425166665681837489407803527606803231032845185,4697654129345215404044088389617343442717496478317195007740379582566290164545057749155676381290943264841638786,573444107586085863258959533805238679284901936076749726127564575631374017011475170601834163128802213995395,568963797548923816219449302478620574421264669906943093488521896258361978545929083208931006299493533590404,69453588567986848527576061160034446182988947429315147551286417361143366317358641946260727631251088261,8478221260740217808178798779022971927592863355862450987997282410395860384087328132458107270964102,69453588567983864284600744929484535140657602186677704781981840296476677154113714670638036526924145543,69453588567983864284600751261974843247935688433814903538398233429418181299886786763357262347254211464,69453588567983864284600751263852118254262721783997157132937584352484882940317131906361468936127619977,70000501414317121494171397985808912387368811634655687620108455979864836435244308399283794442503431050,4697654129345215395891468453608928886432528382680124676922930387560481140193206581949275308369799723828224907,4697654129345215395891468453601489244477932291214241791493386924166780225316898781732490989418818078062519180,8477333126528329647385008398480963005455565627927169646888502993760437859259229523678298588782228209795376020,38182514110632894630367558519115129354793941638333771411230839186130875718444154047087905471977818425652192322454,4697654129345215395893955191333737333223861558579263353876002040368933771721769744524433948618523805116113815,8807603649199423508030416731121073619516293888581954520262890239578002291950971042485448447969660461683680153,38182514110632894630510160985137647158963292111666181844576008216898835184316076245831420982207474619862982173600,774433390889104862381371884909857977738729138164424980772308183206095468795883505315431089580551028007992207439245207183921685838672324970259365,655096535529168849798769409223406694638805459313126384627056263793349392027866131489623513961633493758148805014954918,224758866656804416719947046503339372474327102401700671312626890550437169359388585177303044023744754200148754679035200104797676456,11062487347334487942603347811156493483143111593,350923655655844257118882007346565784490,197990779035326123279358361842436785542311755900365041445532304633810510931635549699491412141498273594071953061862842928003657928494257644465,8807608129509460690444832490111597338271635202569988197786703300435863627615407344713375813282406050492949426,72151925796941501976124067759298066081121773070823132820324306357807361310188072516107257696539459131925902500787,76360477402572386522163115132404124450037241667216178500909372615370960034495871718438461534834446633606387442613,4660951429520617020325947264367912043132079385067149341693845121643012335500833388504035069641438248080352182,69453588567981377546816606605902337860770073201014720391537516198264890109269097592054298150040609743,2582562669242502914486982370959978830608926936022287932557452705357732075050577582168366149266293660477628000061643400147,148163605143427302215554405887696116174316225854490058314246764996188034575241369552366363630484989852698334609259052062484277233856457441055022323794542612307232844073272287960163112850662399]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 113900419443050819605366820075868384385050504942864117269204611172784334481817242868839919294129300872164791475740828367984794542048620544226466853337351170951438454668303939498484692026902984568399178116695167033505444851313000953136079823178907218960863249984631076939134182080967937758819828806665463408959735097094309581705866064864405046237488836712048141417208799823172134967939049740297311685925691171811335787416694050750992391326029278846971791616243392496127751160125477214075859673086254287660991761512930684281783092786021698115836991748773251726187524929345315350740002459837026191756748488385185090617195881457181902731069680644780270799342494536701651514075113181547563864330190945836602059448505404060434497171886817178498843285258790563726385063462583251904192056179311590589580149356069056390685666104500521231602557201297784101568101472059630131814271054519948434971005428583356723239542468629922506982024348415219101166761735116270742086932986216636840980135858084106561657508399172115680292779821324619635469611044985260780613144259526714023756140877258884557151857195088097175424805685290341789828018901975056393209136587555181372586471374417171360736373962459831819445257200175101046979188814991315780245052704243529976328036999090594204484058684294322390438283263111715520153200827714037857327513823159041289053043806012501606541456762133363322420786428938294647976260488227871830786357303038301144827380207319328114145677936993526279866010245261540007184035941786018558850901822971439907688016787042660108819535963096276417714563453839625184874795126591837284053368888359798845975039784109223224099054407542820686241474399300949211816445676702678661078168189814859237486316844594971180433000688331967994314486292353861422905905137314172068527846759275576032026879540859304936624400346556757703982463215028489202055064275721611812005914541474280576996024427217459470323395932454695491120041222191478181178285739666135959694297692572530054143492260099044544940362998596443228364435857829569388354729423808664464006617263110300313022898557818561744046106413818908816342193993480194488569849815570695556892343954370739902660717694953048564255150951997178578295383651166053667046910151128728022606769906062803453791340351843014390095535417870022315660523306486253319389899820057812273639230431156005872808300321739948202405549440208837496185623230300799903806156548119111772728822330362838188362518623094865636245314001226240640788944531328290484771786221985660480562686099229525507182461197065631978245339689130268269318094415678181557634971420223666503359460372251906382579611618349181587201472063614987617000338169169916374760577020091708022680748158134384599789022694066979933615821596462795047265933795110528593981031952584415973843440512665675690115096064144341433132034804051252283355028208538480405355941391645915468618099523577454734826092641109311783506963703566065305034467790788869995249238873266724184002910392859114681048102790045840674407972109509298754435170400465757181036649841494160661799078069327564996950704491040326627566995694940047314113429402252388613486697176266570323004519685343180981457821955901491230650326431565805860988267138521782252061940429389352)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [24169106809998040336692964968422176044019125019593783473794732650297734143621932394598721899219162920956319644719568561800061752495416355,8478221260739914251320385444050004425221930225764046626199771734807920091507459013001580543845575,315254232085266466592862761703408297472239730384989014968459424368766532627697585435265208277295427464245898236765387,8478221260739914251314053064169838695784703687521384006239046032521438636536556174736150027674834,38182514110632894630510173915724022776297456336884791934581401543569838716511144245136875002515376737470950515924,69453588567981377546764732654549717371755902386045296269117039107754144081473503472784400667069490390,38182514110632894630367558519115225697431021171382407027152840594914202884125158460770080751959009282271391884505,1463414912705849023783477418496444343959243111003361060849373142847418310826080894863633928514567690204441134535270358038021487155425565550421220,4660951429520617020308539858290421063817619828898165455487487998738106105283188193596508023287853706521978085,379773847114242552179775456981076524714216637836187512689241922374470247019205710339264044348285812025827368288857142937753068774,568963797548903444863096608377584953272801342964204759281821788746110406816137804785274011114595864913128,69453588567981377546616492543972041155126004550449345150803632598098186469195121004890431447780926697,568963797548903444864067942818269842661538993290492871722005093272120780301607478664578579764397312419051,573444107586085863756282770184266060006701080615964866534715486773631541141211721585436232129244444075296,568963797548940114993997755085896323727097870455338759522240234937720901517208903180547480008900542047524,8478221260739914251302292930106673769686997259356439140597698299703834510706669665787200476915052,857891689842666994021047009950258130373009268323624653164037895327517994241680870121682320523422427358574,8925191253242001990347982154868087,69453588567984361729268803578452767399260246500319655139233370053802918357577265918584835485458343288,24957425206978513154314478818998873202952995958319590548384720940317743363344256439945527163853953343659575633065451051918714,15577732467927930598208705726162303,312791155594311392868219118861840041056199512749193705700893945734670505811347444394892004173045387895607464919410049,44293312294093284673658001304950331007119327032984272570350694005696028013831289194148358933842309673217378797244341121295747,312791155594315872084230347609869916408677233596314957678239653576971401100678754110497905896908325461633144165868932,4660951429520617020308539858290432824393435201584766482806743236683862656753559382418223190763713624264516998,568963797782584064920872655956327007099333445660726559624020141214317107062417258615127864029340986615291,4660951429520617020308539858290421063817619828898165455487487999094999710186661573966016298942123712157165052,69453588567981377546764722701679318618906159953256971712485826398021733993176304594167362319254922749,774433390889104862381371884909857977738744821298967739114609761745128323071610069218549047270585109894809264888430683336749086470371283243738622,2562385146628598930376451021716193616332430875319416589167577521651922483446926445993002734827758716647410591618169939455]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 28109969905486579971858167409886699661669256302059243037145393803083092130891978682755596498302930669192863830231013365709574830331166279429549419505676888452614950333247811522788174185316170125609355574634198553710063380397622360149140325403418699252657559489353721786859948695805393054279793499503616593552294664785378944436930418736411185800571533765607421186344419286442534980900490755452002874338978058589796910428539058385710276423573572709053540676189651936007036054486906918675751414070993951730270396252819583658082461524443350911587352224769770208055784065611604752357899461191104928503074071217071919728601210368041716088093162024917708323468307818999102559349814895102840395867434627839901062369391627460141947189117003999235090319800106294928344533658314945616199272035476207822266241032578717462449151803115967044566067837503335201987958350193417358636123174070871167016797284036379295688251751683118087312821167058528095264257516487214653186983611802445245405496245835061931667009354270544809952564505543162147537037299604412166423084798837853824499472082179110706881057936430457997448522982769228348941564310704704163713716343370812469787233786242728075456605846949959617628871757224686707338792967593311011769946841837168085777148936579558272447864697044180663779373253322290281442257189429784674005735671213021877687591830765082645763562642739232542559553101998478721335123167954126982994522453082237358700573255817611977882840892241785079542431972037720846529840287531918573432638446189403067328352090798658692007607006316568548552252894590340272792347287968430517070060273961964457627278394369130672962646883460755554773657629750128367981510767394194819102494711716627758818442828969851700498476878214719107617335730593041554403559331838085103931186383651896806206430347649661398418885220095692072677715738803549666676563496329127280084821819515757003857528945922581713586053486896005543919650830550645226490245612310040170043336056770579663858746630791147453389908060215191739420822741931907666027955670700019153108343513798171755288176320511989588442179317562008245128006250154757914486156206351017760297749816471296875384926963742475894212737335806911208717795719470747727147653689176027052687958171304164602847530523859522026859418451602902006979454552576638923729134908112938355607198419329042002891772334387609847632406326501146875139652504688930947167579703523500676300178767314677674938093515012107458734481243061250820515391946185899605930620024641629127340798093854629558206350421292095890612703708212523055971906327601555366370630223738758812895029304989191437330168845470768886888141484759503079006127678099283034187388153822756886556089530967702968025921746463741209643761896127501863084710353202392044059969147296567491197392555824263678269747305473199387601130986479833310803360823346035941785977232318558879275411958695488)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1408686131779418408911284301318034998701249770599567864976732728527084250283131734109898400918725959059475845352917229525555287795305,69453588567983864284600721408995310284892676084512491947012921523701795807319718666534539155097101933,8478221260739914251297769801620841105803264017754537269197183930396801086314039577564569929885295,568963797548940114993997755078657109348291819828305482866563667277483912310083828431264212455665044661872,69453588567985853577546376838826480811475244807542660618353152784652620157849079890369279936302261874,2661936219202923937305483705307756068396888176624968180158959573730916270435289380896382585802024339287786540184711389262539147814748,8478221264222026838673243760411843760469663685110457296994440899013636474733739475390373937915884,72151925796941501976124067759055225058899845748721692973428325938450957846027536474954682620036719589834954483693,493918206329934802668811252579295637430258987908063693432621834697924797876048414724078053092898028920623129744360227397822110228802196934116470617360442290835707504635,20991059121182835179819093620243715065573534220290594716099057248468387679271384265832659471941925986249252111744187303569407]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 29495548811205668904559282003396192219914472083921697017465868531043566293349708031765933939070062919009468612429048630878111472943382999129111104660792686379940808336622287337992704520484110588612168768789825754479693789215220781287321158319443156281042277420946816854299447682480916330632405245145252921172444097874088853479207380214560802842746193562454647766803433010213744169389284123379791180685033989752899519753298734574576283763361529642377977846504922344627285197384640836002938349671411158840139196483965605816076356180327598935850977465099278315523263609573848310100133197685063399426069461592739488899827335721471730956627965208337435176498099006120999214902869211124549720278389412383012980658726956263684774975221424815181558591035717538128509623380394658523592229438397980245886307351753675395060625831312161595660700081912567770657355020008842455800279469472007414800599429447549059882989078671201777302476831200578662313206411187617172588291091833347062375160372968977659813110026107103474813558387861452422901659694587923274386905824820556154695352855617093917296160247520265001561940488794305555415325374766540300806790477008939281350987236717283488444645126962908093325771042241778724482851520930874408782737959210689273689007279297375271584622362569412033034130202488938577929544165627888956279766095312315337538448070417679600331647686701037117169499033223792363067845613073668767770961722949146701265498231888237264174513000204830809200701273689484966106712463922652577167275586878306412994177666803976680744514620810161670332531871528022901099040237854739205248582507917797711707537049568530412576851183075473648145005664546464127579642495010292673559162503764902305794832683992552916109962413577486934319312728758503355365933941682646849227969005475200144497940401277742576356539993992922538307434694657504982799311766178220130164566007958146738670648432391348393747888377932774032127206154318968629907589242017711479034521236718770729485423486099703874804922508704295811500005247858687475911815793899900883086721913127635528011528284232512744898883110957778054454385013158522761104499247119097745281611872132987099912846883812892783767716949428846865465330546170990230106539594891434788994798047650725205174200107845107519937516422362743850053270947321674156766704103648797418067586649685633614358652605939008803772290136866591925997775273658077260172050743946368195748125340713313317794896592385780379004454064588880100963625055172225177522593559112194416095896288736584728916826121791263696441749107001046318589083643947692372743208887228777883135641439040444265360608295797515490812889073089672054243246829142423650849119296118003952932014177778560890921220933572131944418861839481196989129561788971667569276597795308477065712652982458361)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [360153210198844437066531618221540908735450913562459249915444185652327605763336864350598507262284502296024513606657253085397755905,69453588567981377546757319246961437635647651363393631421968081758773139696833586010704578023023290372,1034939118742665313878901191711006349608941119222064276666487133289995009099363544580382369797,38182514110632894630367558519115129354793941638333771411353501688586237625849131938636330903101331858502633760774,69453588567981377546616492543972027665278840088617302221160281250465827678982238584591443079276374025,104723106670247435793584840081818619430298982949661212544438219644472411406455184341025673891750717453,69453588567981377546764738082303967774111846795221376293485917606068401548803993108050796316555585551,568963797548903444861882306920217415016799295519795587828062499845960217930046968389923908258347001948176,5651749553597085108053924993423476912398238425332291212891230644769452983925580739608681640077512298442369041,5651749553597085108053924993423476912398238425332291212891231010144862316651310330156060925024609631945730066,379282492154407495312816157049857006521273296325198885814312668652394185506877721032933368446502608630252407816824852,46299132343067321205177753546125122866366369180322129616004964435106712098007534224648354618116047296480350939157,379282492154407495312816157049857006521273296325198885814312668652394185863760425600198835958868216029052869648951318,46299132343067321205177753546125122866366369180322129616004952457734794341059835039581904714492515853484731508759,30994037522091017821628407082887192,689573290951014021023525047518050825288660987542396890224099595309073577703500808323821157004887684914378030870276127,8541878467055443811101669910954673845327560714119901786406757635787961607548594741389246110435321111928803129508530197123962895239060900917972936737,5229161496000262736144474482723,3288646620281891961812771541636974024856409192525865547375694180496055782297512696064552097434166623656706177223352231974,69453588567981377546616492543971933312048326833247754398433346154460790910651959111333347306642712617,8478221260739914251335764080901835482426623247210512988961534154646325478918949473377631506376746,561516770812731963036705353451902188690896379839624773554938966269690799593207673484962433175619141492196838293481516,561516770812731963036705353451902188690917188218389539604731135062566620186996511346883646300473565756969017174763566,8478221260739914251328527075324503220212650060647469994720704780604722943666483374377136935774256,69453588567981377546942615537763452877374220832153784246510277051733763052451224191326159489728620594,69453588567984361850685609342560834331726615676789586804383797494561638435815541527266353310783875124,568963797548952334723118148324517732985104751437384930053209798942872376640770692382613544039685246003253,69453588567987345790104068062413766625215496601830189541288581580866362398832916662345335296007186487,69453588567987346032937679590629900490148234954770052871589436462383802555309467879708370946658248760,561516770812731963036705353451902613464432927954519076047240917403677717115486737320417410705829098664782747249256506,8478221260739914251328527075324503220212650060647469994720704780604722943666483374377136935774267,169708030595536146032553915308398907870151623951999621673910943063958866505366370236144713328886805028589562433368052178444561863676992268349,84326733843341228831164230331863429627314070462600904445395821148942275539540281380572281274983659157787766794302,4697654129345215404044088389617320824866265841209363281442277439635868165136012218693515607563013978381723711,68544527687101069706629071466235686076868627577250135380311528358066803789131548890860502442583818539320968587329,82523053139770924912145109233529218790289546265039314784692621682805539008252262095992160444224156793859240732738,72151925796941501976124067758994205395121235579453343316268673437170594837425416967971225795104855412919104546884,591068576128544784188408363084169696924617855410873035712791015262257999313848215996798324625852639680362686376421445,591068576128544784188575245221981600149419751528661283204032685148981902914490961251856969280534115174479268109461574,573444107586085860275020115315759564919025343588218985831522431192193529589074965862782629101975896172615,14632392676176641463015110111375730623852010710605769242410691539795380872196323059784,68544527687101069706629071466296564941989522574204494337980192985757678001272711114203728284490619011832721025097,4697654129345215404044088389617336203503117672266567974463723905998629927555850624080927098023390029344254026,8807608129509460690444832490096775950849258729555771111705591248230645069578205352516325242529393169899038795,1075146929833914002445119207609429708748419740952158049067702543477114777486866423203137048096588553103438,72151925796941501976124067758873047975397705330667443659862337148770513939913268106685479513447964861229917382735,72151925796941501976148513185964124390915393650125736009011941232710940645609112205428297832440726111006385875025,8478221260739914251297769801620841105803264017754537269197179941009091324859680550531819980826706,4697654129345215395891468453608899938189120527718538094867795270345881745387875212409856132788958766043342931,561516770812731962216486331658273020667329392052566457784508801265125559835705088164040215056795045752238363193223252,8807603649199423508030416731121042860696545121597696252202203905163262940346231809666459721280232454558427222,1408686131779418408911284301318034998300670719427352808826604497934275932817654339275142372259744253113254112311215201516366046799962,6261379341176764558721178977235215558226224495486011557094992156339238590213840670895906731183465727325713419325515161279538698989292750294031776216720416548981,43162166088271974650792054753634528,21807690629741954180518496352547082526025952291223368856007618048456960576058117855758702427008111556724554757578983091608757001502435554,171958756320718703978835283466239640959734357114553113473752936551433325919514932911927644551942324880250625527000804796517165285,1075146929833914002445119207609429708748419743764397715215382466984873725192611000379457151369125839350000,661253098997355487175688009239054134295849168574136610667918529550136736826475392764200588033217630285105324011661562,8478221260739914251304102181501006838052730222144879812665664590920058964365730393523005046237559,568963797548903444862428815940454383569224488015700471742313232064027046306000268396471611458356590520717,312791155594304672812271485899808647783636342798051514965120931781269295470406443616167236341740018930610332676237823]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 8959778473618601341735732007347016485756514533557998214393263024050505860602722946439866601487884498666612960522862735673328153354381188626215807831779873666029506092048780209139642210967139517647905472032897560002471461049360181541420658317152449088255129382267957055328195646482600235864258795434505974721501787318379984699550627443400146695821829516498297328224830084972785594023205691802628654508401569681634698513798070318289299710243524989391295861349654451654737472983842778396822945298886287190412590525636441800966757147843751412775772558942536171188576386226475512150105493961363074683396959243280410863141273852827653034924235932301696955209171914739074513097963300157632807252815967890388313364537400944156885493084509028251291847293593771957723416586759680607727375716493781958343053783146251039181613230972538373164888032364760361901749074842836907677134371407475480170637361678957420612012144098718204639804058273038219716872445012397542281135517457783820483992333482512799645855144076784910569289018435339968372704472420155752977415327106703901253037422557368926518413229645529396409379755827267069252327478358433173490858381453807355843634702507487685007359079932534843047344935761290644244580700834857609040308566012394143069281642922571879887233283255781041935240328551737315936416535706673382847358389115857322593724573196309091169942350251886779719777175294276355059944982355635418003530586393675344543571029079853769732785782957774324549192062611717414599789964082331313416412695338097390216788002310926151837990291782225117251865180974986662311141004510795141285194762334965886371317933339876543053679656761619354080362528640641350292109586746999082342941176677113977370410337210175641327940563596521624016038898092171990252337300871653812740039642777864640686293431476503962620684161049124743540708840182485273685471872100453677471186989982886222393914807958235337808575652981185630167414360455207700215884320508938022396104689196213050510401839081041805102126248550624291349109940004239768527423350232549106372025602392629983158219280574131704239715456981087849263785072130523793314023811744760704808067503615514657193100121908261001033422102593728858361961055743526226091847521652474430061551016241249264428221004547444938161334815665790810586218744026803106039475802777573986810658676072943082228393882578516701292506707684808989814706826844118535190765258705169180812033776136272666022385624620690643260423118706117514528119721541702953057957322269813179339012511102966863837749425363956366687430834989494735379026818077870315187229228634025126179834778298649934069936721150538154550199409351390153158375798918615794222997692066182398772121757529991785400531054887061862023304142860346137039334304293802379160180647326679451797229003236333222608087469674544020510230657938939201127862698666972222340910024944735083124087078486653933692216534071237040650880605987849944187988300353773834551624007338273725443125472263083077364729609754256002866481950370315358496024261145424789723256324508211961262635892419301231580098856732268304677334007548420624312412001429704194718788385315368109155725439484428589311722404)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4660951429520617020317990153390097357157100769869063006654226662154476140603915459674163073116659708598528691,225985959915697976704659801377532422840,43964014916851127571598097927434192960870472846979888905693870318887647187906966163409557499367864629771767102573189749910292,1034939118742665313879895285827759623442442694823876939594470903712675187506923206201560902448,69453588567981377546690616671180863341354237249490384524424637521902876293492085537274912189911771955,312791155594304672811971039388591139674471969901230255400803230772213364719268379822163596863599940012242551233948469,38182514110632894630367558519115129354793941638333771411304461828720812043274447064453568598922591152530962623286,8478221260739914251295958562496573890630899271636688769340008075495702005786233693353063967992668,1034939118742665313883760263781962339163406158106752073847843524737090603977814219766888508253,68544527687101069706629071466296653892931686992141695990593135530968115184717733579707318594297661878314154961758,68544527687101069706629071466296653892934227077440129346280656135567214378295472576523872930827742965322477579104,8478221260739914251335768498262140243820095316425022491029086554166719112939464293938124048935777,8478221260740278546226270671699320597134596640233103857957006530097856244697803812485510989982562,8478221260740278531404883249322847582917510559121051652738448492895864047647233059472630396070755,68544527687101069706629071466296705745170035150698129400297963550253627577574064614308756281090869540983333301092,20716312328556658451239491614794788558368118158203078817616081916987166321455855741716883951280127566966499320469824346404928810595232613,10293790752360989847554227335432547561927987117016711968432107073845492619572788254454715593541049085755239270,573444107586085864751475633498208108504182841944502353691684257768050313126954606865525257834224450382695,10073614885225942982439588529483547215611516878056556980553298545264348023468293712879993812442477019845995368,70000501414317121615603041420380806264529460887233762918887015526390811717406703458262603034020391785,1042709773810478980847371815302084209634712001235339573535981156712397657171459319017241956816301723601883679941418637146453334175018299458431850,8367251914929329798172494075475654900145205392358947062741722776581747802889735243423398089818754146063461227,312791155594304672811971039388591139674471969901230255400803010053937518127753417270950332271850448169110035111193452,8478221260740217808178799000121497837511312998597716302125600771936254361336497310931334457305965,8807608129509460690444832490096807614184290201497490681135539202730775627430818860669705612884836403069954926,38182514110634261729032024854720448780356107616737665732206988962032641735922699476379129229220657968333235268465,401446120639879389869723088578732180768604637759505071701134543517584934362483893610499548202280074743722888495475570,20991059121181482419291416438749956171842572889960096859588981512626138417909537708975542547844522070434508402296845399862132,2662071610075922141176574261785532534915277379299727643555617437555781320319594464814294729859388617764148624548332824377619109751669,1034939118742665313882876840249573146998614509356380614589929782788652794498753416666242198390,315254232085266469053586715196122447550906334106446326348828032655205011423138534907464483047087154299997087036713848,1034939118742665313878901191711006349608941119222064276666487133289987755544445856805334133661,573444107586085861269666588166996736360539473453973347898440423214327871380254158775612431087978217057183,8478221260739914251295959225091209456461523533640650963448085727372545864819985524751779399576521,568963797548903444864310776435226033942126006655969458598473293020516663734050929093418127539789596044277,21156353386434583710340977008638672897755564081436903717638990906814444980045534175169218527130667928806021739359476817964031]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 38770816067310973552605912163965217067576808551248841226721076564877510505011754730723666963111226835732700648419882956876368902913587477919653161460129788846139983534734901299247485039445675050499320641937523911818776222419215631985470592646420671552384823050793809237313320640860114056008687509776812979514952592111868519120034101006705073169437388146949210048118987073571035094935422503338547114353047750499863840233434442186672807678733361760337712220517376414912474350408819006553883674186012310472636994343673660388213420935927914007002460158600540285164201133461494824627506855642635619653794231554537915957644707201877788649686580591231188634586876010879240255666665823306551246393530974170033220245405262780284877655462730417888126761667138105301617089386511170702111905829261764535685019870720616115850008170649566912726936914778753563262084308541843522947552067071238706572162045949337505673850981548727940418051032851412010943540428853361477156249296457161468634856353177311434684988411054901179974266499901168632324977991219967554670911173485124194178080810712457605532922283722053866475489413732240234922986972757333659792453144781372143715686237159789608520520813050577224856697614950158330996691244215381117764070694296409941547733900786967636160260931831335822086734840164601080952592882747749439067393205736382308849785777420640841885455765105380227578356400063129165944759820614609141295653955388138693499288937807142858615750240801362260568681973384627639600451032071905970925095700738659834725973351180300347082258353978512486057079229815352456426654976684971989458391745296525826567715403897131803016600743497570413087607433810557590933356514817564586627404803748095887951340533486108986092804434619835887667438942375945296264700532412468210977936642408536830153999053854196677824242227656713514967484810377451872740384191308303523622930223045540277788352403456066185184516943943971826298541973575361833655938578603822910329399134248122524812384221178364430659243973482448447399986242270508566653908363867770835966875911283110491464257302399107536434448895198432800512915590246976614534703405050417208089673075606328391134966620778682648739815257833039021160321839812411801158002365277833658568601185813224106852162838140328753529906756219641924988649548122792467182797223192649645026009837056596509896433797450942470516437715486137705397484491061988312712546448472718332220976178584181721317723845813062552773651505144355667903279426164718589573789373841140925971992683365869889548195629591405506119510429026239018068763030549435065970956559074007025581825757443014403475367381409492494142812212547352566856339575032332245812932174645601678901603532232576603736282307682209508095457700271914538121304770533253222069760039142693580341317681762650094517441165032703698546322530712402316583569981604516725948200866560718539533027909164063029700963063815325056921595757893643089108127752213)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [126335341643391761948108055628784954786247695217537143147764542637937810794443140923239849]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 426 s14 11264 (Replay.Compact.unpack 426 11264 67983520632287746746896006159331618033988189134359252510861181802220558212283782309881036665764174392755625680428609691134231716706429022562255433765474319044781563889733807648598804253463742746960294183049580336342608193328587341564912045942258624452669236439739348417452102234670069687010310472541692540373352568033308998066721718558884690307033370477070805058878087566340950226262604915616935331379871977685107884155133238807901654426891776997538586414819052879886343092398013885405181401700816207667440815858813708551640897108390381272486251523268387715272567856019091571520525754864091308378179899481238768326427765015576424880160150377050893948163356099145834207917596077385488611397384350365388385339045494509639206654053921112011205553803634977247162311658394841925090019741814764911926747649566012176689284105004333336761348204233839222997612736073904812760814801443258184334980146400554779580583834535476916294116975910989918626273371970403022396915002406338292634457182518832343936259238832474456779101572389585811243618522776457021475359414974875933742417206277629736232210589176759315112885008208201616722889093936337369411214949064688874005568331324601309176838773767404070098607215478961286707135448112329374052254059510148702474069390403244962393662360417955125101444849848310619452882187397356935293519629390880966483512050502527181086745431115290386690504155457676244362492377369009975536419988332360368865434240336990421892026820369568602304172338086640430809025015104766186922712355539316981613644540591088014056273133025379353137541684754001947556078316382612236347556503420091249393199159587397930594172041159240111815452556118109922682823976485185272995486235266697682803122113589773382114540384721430606661307410313176008069777243307306450298709863074404516789810102189381352888517940135253082193816607726874797749310507477760339130823821407138074482337259482758140026184660868655431586557811287860596346526564241194019008230188138822115483921603078553318225675444996432254632197864726511578543959176969464292876071717902417148895719757065458228198542968534504879424918322852377133177470450188862500410302280476989792899340240329509109367143530132983728539960739873684047330816794084865095523376315564075425771236260345190521502157024885)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32570059061724203403044916048043613716352054450854153888197990963786843160584 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))) 11689
  rw [show get s15 11689 = 32570059061724203403044916048043613716352054450854153888197990963786843160584 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32570059061724203403044916048043613716352054450854153888197990963786843160584)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b32 : f 32 = false)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32570059061724203403044916048043613716352054450854153888197990963786843160584 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32570059061724203403044916048043613716352054450854153888197990963786843160584 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=64 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b38,b49,b56,b60,b61,b62,b63,b65,b76,b77,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b32 : total t p u 32 = false := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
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
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b38 b49 b56 b60 b61 b62 b63 b65 b76 b77 b86 b112 b113 b120 b125 b127

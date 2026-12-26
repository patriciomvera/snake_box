import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 11545476112387) (leaf 11545744547843)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 643768717489364360317315907589) (leaf 4227333))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243717) (leaf 4309253)) (.fork (leaf 4342021) (.fork (leaf 21441080778755) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4210951))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342023) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (leaf 57729259741193) (.fork (leaf 14844279480323) (leaf 23641312026627))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24740957888517) (leaf 663578176264681548157429039108)) (.fork (leaf 4342029) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 64327134912533) (.fork (leaf 47830836387863) (leaf 47830433718279)))) (.fork (.fork (leaf 688339999733990172990103502854) (.fork (leaf 4210967) (leaf 13745439023113))) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4342041)))) (.fork (.fork (leaf 85216110829595) (leaf 85218258313243)) (.fork (leaf 85218258542619) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 15944730714125)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 35736342749209) (leaf 35736342732825))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 723006552590849306451524206596) (.fork (leaf 4309285) (leaf 25841275035655))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 26, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 2, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 22, 26, 2, 50, 82] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 56628003282983) (leaf 727958917284696619459446849542)) (.fork (leaf 4210983) (.fork (leaf 57727112224777) (leaf 92915779313701)))) (.fork (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732891937394506634678946267144) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 58827026571307) (leaf 742816011366238556284191539212)) (.fork (leaf 742816011366238554634722770956) (.fork (leaf 742816011366238556284191588364) (leaf 742816011366238556284191588388))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 30, 6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 30, 6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 742816009595297080363077369868) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293)))) (.fork (.fork (leaf 4374829) (.fork (leaf 747768376060085868192602570766) (leaf 747768374289135386171611070478))) (.fork (leaf 4210991) (.fork (leaf 35737416622125) (leaf 35737416622121))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 86] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737416605737) (leaf 757673105447744466510940487698)) (.fork (leaf 4243763) (.fork (leaf 4325683) (leaf 4358451)))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4325685) (leaf 4358453)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32439015923739) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 35738222026805) (leaf 35738222026797)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 68723839311925) (leaf 68723839311917))) (.fork (leaf 35738356244527) (.fork (leaf 35738356146207) (leaf 106107234672701))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106107234672697) (leaf 106107234672673)) (.fork (leaf 106111529656383) (.fork (leaf 106107234656313) (leaf 106107234656289)))) (.fork (.fork (leaf 106111529656381) (.fork (leaf 106107234623521) (leaf 106111529656377))) (.fork (leaf 106107234557985) (.fork (leaf 106111529656369) (leaf 106111529656353))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 64, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 64, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 64, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 16, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 64, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 4292929)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54431396159491) (leaf 46734143692805)) (.fork (leaf 48933972287557) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))) (.fork (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (leaf 66527500640329) (.fork (leaf 4309321) (leaf 4342089))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 831958574674898568059919368208) (leaf 4260177)) (.fork (leaf 4309329) (.fork (leaf 4342097) (leaf 50033618231379)))) (.fork (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522)) (.fork (leaf 48934106603603) (.fork (leaf 4243795) (leaf 46734814781461))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64327135043605) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062539150880236142612) (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044)))) (.fork (.fork (leaf 841863304062557166928214507588) (.fork (leaf 66528305946709) (leaf 68727329235029))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 46, 58, 62] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47834326425623) (leaf 65426781003799)) (.fork (leaf 65426780905495) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 66528440164439) (leaf 4211031))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (leaf 66526426767385) (.fork (leaf 68725718605909) (leaf 68725718556701))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4366867) (leaf 124801482776643)) (.fork (leaf 124802288083011) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 64328209031205))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [57, 33, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 18] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65427989127267) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 66527500755017)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633))) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61030076801067) (leaf 67627146567723)) (.fork (leaf 68726792478765) (.fork (leaf 4334095) (leaf 67627817787491)))) (.fork (.fork (leaf 64329148555315) (leaf 67627952005219)) (.fork (leaf 65428660183091) (.fork (leaf 63228563054643) (leaf 66528440393843))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [57, 58, 59, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727597867123) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 921101138278652443468940214324) (leaf 4276597))) (.fork (leaf 926053502972486242928262037558) (.fork (leaf 926053502972490749277473914934) (leaf 4211063))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260215) (leaf 4325751)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 137997098901619)))) (.fork (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563))) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4235779)))) (.fork (.fork (leaf 70926889590849) (leaf 74225961426947)) (.fork (leaf 89619258433539) (.fork (leaf 107211444477955) (leaf 955748349207967563039883952259))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4571523) (leaf 4596271))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108312969388163) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 74] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 82] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4505989) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 109412615250051) (.fork (leaf 92918464454791) (leaf 110510650499207))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481)))) (.fork (.fork (leaf 970605443289509502063450554376) (leaf 970605443289509502063450570760)) (.fork (leaf 970605443289509498214958530568) (.fork (leaf 4424073) (leaf 4456841))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76, 84, 100, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76, 84, 100, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4505993) (leaf 4538761)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 114912723607693))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [70, 72, 102, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4505999) (leaf 4538767)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4424081) (leaf 4456849))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 99516339626117) (.fork (leaf 1000319631452539333066965942292) (leaf 1000319630567095617528907464724))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 66, 90, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4522389) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (.fork (leaf 1005271995260933923337441165334) (leaf 1005262323854377006304043515926))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522391) (leaf 87421711769627)) (.fork (leaf 102815008776219) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 121506572230805) (leaf 121508719730843)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4571549) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 1025081454921766890906921844766))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 94, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538783) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454609) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 99517413531813))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95119098552453) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))) (.fork (.fork (leaf 1039938548413040041170150916132) (.fork (leaf 1039938548117874121592288608292) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4506021))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 90, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 66, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 86, 90, 66, 114, 18] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 84, 86, 66, 114, 18] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555173) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 100617059360903) (leaf 1044890913106887354177939357734)) (.fork (leaf 1044890913106860332580175134758) (.fork (leaf 1044890912811712427400822308902) (leaf 4407719))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4506023) (.fork (leaf 4555175) (leaf 92919941079177)))) (.fork (.fork (leaf 128104447402121) (.fork (leaf 128104447402025) (leaf 128104447385737))) (.fork (leaf 92919806631977) (.fork (leaf 128105521160329) (leaf 128104447156265))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 116, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 1049843277800734667185996464264) (leaf 4424105)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571561) (leaf 130303739076749)) (.fork (leaf 1059748007188411278802929418284) (.fork (leaf 1059748007188411278803332268076) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 4440493) (.fork (leaf 96218744414351) (leaf 131403384971407))) (.fork (leaf 131403384938639) (.fork (leaf 1064700371882249584611597336622) (leaf 4407727))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 118] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 94, 70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506031) (leaf 106114751783081)) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905))) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 102816619602099))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 84, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [84, 96, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [84, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [96, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506)) (.fork (leaf 4522419) (.fork (leaf 103915996995749) (leaf 134702859460787)))) (.fork (.fork (leaf 134702322573477) (.fork (leaf 134702859460773) (leaf 1079557465668652625654730358836))) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 122] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [94, 82, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 105015642841239)))) (.fork (.fork (leaf 135801968418983) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4522423)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136902151184553))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103916399648923) (leaf 138001394393243)) (.fork (leaf 106115557187765) (.fork (leaf 106115557187757) (leaf 139101174472891)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139101174472861) (leaf 1099366924185760434108920725564)) (.fork (leaf 4424125) (.fork (leaf 4489661) (leaf 4522429)))) (.fork (.fork (leaf 4555197) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (leaf 140200686117051) (.fork (leaf 106115691372719) (leaf 106115691372703))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 78, 126] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86, 78, 126, 30] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 106115691421761)))) (.fork (.fork (leaf 106115691388993) (leaf 106115691323457)) (.fork (leaf 106115691192385) (.fork (leaf 141300197744705) (leaf 106115557171265))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 128, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115557105729) (leaf 106115556974657)) (.fork (leaf 141300197728321) (.fork (leaf 106115288670273) (leaf 106115288539201)))) (.fork (.fork (leaf 141300197695553) (.fork (leaf 106114751668289) (leaf 141300197630017))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 4424129) (leaf 4456897))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 88, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 128, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 128, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [88, 80, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [88, 128, 32] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 1119166712108022117865006071876))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440517) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 118211393151111) (leaf 1124119076801887445271303995462)))) (.fork (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 119311441666247) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4506055) (leaf 4587975))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110514274377801) (leaf 119310502109321)) (.fork (leaf 128107668906121) (.fork (leaf 128107668906057) (leaf 119310501617737)))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 68, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495734758279361364104) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 130306960629963))) (.fork (leaf 130305886871693) (.fork (leaf 130306960629957) (leaf 121509793800333))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 68] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 70] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130305886822541) (leaf 130306960629901)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))) (.fork (.fork (leaf 123709890896077) (leaf 132507057660109)) (.fork (leaf 4440525) (.fork (leaf 4538829) (leaf 131406606491847))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 70] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 118, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 122609439662223) (leaf 131405532684431)) (.fork (leaf 131406606491791) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535060736335292688089166)))) (.fork (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 4407759) (leaf 4506063))) (.fork (leaf 4587983) (.fork (leaf 123709085573325) (leaf 132505178595533))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912858316945) (leaf 123709085573321)) (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 123709085573265)))) (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (.fork (leaf 1153833264669796396540917596242) (leaf 4587987))) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 1163737994057486516208356474966))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123710025179351) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622394969) (.fork (leaf 1168690358493065901385463300184) (leaf 4424153))) (.fork (leaf 4456921) (.fork (leaf 4473305) (leaf 4522457))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 44] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538841) (leaf 4587993)) (.fork (leaf 122610379350171) (.fork (leaf 138003542139035) (leaf 122610245001371)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 123709890977997))) (.fork (leaf 139103322218715) (.fork (leaf 139103322218701) (leaf 123709890863261))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709890863197) (leaf 139103322218653)) (.fork (leaf 139103053652125) (.fork (leaf 123710025195727) (leaf 140202833862875)))) (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140202699612375) (leaf 140202699579599)) (.fork (leaf 140202699579551) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4587999) (leaf 123710025212121))) (.fork (leaf 123710025212113) (.fork (leaf 123709890961617) (leaf 123709890961569))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 133605898084451) (leaf 133605897822307)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 131407277777123)))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 82] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 128108608430249)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 136904835899593) (.fork (leaf 128108474212521) (leaf 136905372803273))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 1208304440340565946931072008296) (leaf 4473321)))) (.fork (.fork (leaf 4555241) (leaf 131407546245347)) (.fork (leaf 138004616012003) (.fork (leaf 130307900334283) (leaf 138004750229731))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 119, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131407411962059) (leaf 139104396091627)) (.fork (leaf 132507057873101) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (leaf 132507057627245) (.fork (leaf 139104127393965) (leaf 140203907735787))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 54] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 1223161534422098876556561989742) (leaf 4407791))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456943) (leaf 4489711)) (.fork (leaf 132507192107241) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (leaf 1228113899115955198964373520560) (.fork (leaf 4424177) (leaf 4456945))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 88] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 134706483716275) (.fork (leaf 138005287166179) (leaf 135805995344051))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576181) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 1238016210652010589123188785268) (leaf 1238015001726190974494014079092))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4522485))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204444672243) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (leaf 136905775308983)) (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 140204310323415))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 136905775456473) (.fork (leaf 136905775456441) (leaf 136905641238745)))) (.fork (.fork (leaf 136904835801273) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 4424185))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4588025) (.fork (leaf 140204713140467) (leaf 140204713140459))) (.fork (leaf 140204713140443) (.fork (leaf 140204713140411) (leaf 140204713140347))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 117] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 140204578857179) (leaf 140204578857147)))) (.fork (.fork (leaf 140204578857083) (.fork (leaf 140204578791643) (leaf 140204578791611))) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067180253) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183)))) (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 141304358985967) (.fork (leaf 140204578889967) (leaf 140204578824415))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204310388959)) (.fork (leaf 140204310257855) (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 4456959))) (.fork (leaf 141304359002305) (.fork (leaf 141304358969537) (leaf 141304358904001))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))) (.fork (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1351717))) (.fork (leaf 1368103) (.fork (leaf 1433647) (leaf 1450033))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 22 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1466419) (leaf 1482805)) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1712209) (leaf 1728595))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 24 (by decide)),(Wedge.Fifth.gone h fit 25 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 28 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1761367) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1892455)))) (.fork (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1941613))) (.fork (leaf 1957999) (.fork (leaf 1990771) (leaf 2007157))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 42 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 95119097569321)))) (.fork (.fork (leaf 110512260587561) (.fork (leaf 138000051691561) (leaf 110512529023021))) (.fork (leaf 138000320127021) (.fork (leaf 138002199175241) (leaf 9663807499))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 19 21 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 19 35 (by decide)),⟨(uniqueC h sub rfl (by decide) 19 60 (by decide)),(uniqueC h sub rfl (by decide) 21 35 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 21 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 35 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 9664815120) (leaf 10201686040)) (.fork (leaf 11275427880) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 548875))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13825064971))))) :=
  ⟨⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩,⟨(jointC h 4 1 19 0 (by decide)),⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 26 0 (by decide)),⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 32 0 (by decide))⟩⟩,⟨(jointC h 4 0 35 0 (by decide)),⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14362001419) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 16643981323) (leaf 16912449547)))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016))))) :=
  ⟨⟨⟨(jointC h 4 0 42 0 (by decide)),(jointC h 4 0 47 0 (by decide))⟩,⟨(jointC h 4 1 47 0 (by decide)),⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 62 0 (by decide)),(jointC h 4 1 62 0 (by decide))⟩,⟨(jointC h 7 0 8 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664225296))) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336))))) :=
  ⟨⟨⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩,⟨(jointC h 7 0 19 0 (by decide)),⟨(jointC h 7 0 21 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 25 0 (by decide)),⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩,⟨(jointC h 7 0 32 1 (by decide)),⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117657408552976) (leaf 123154966773776)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 139647641436176)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 11275493416) (.fork (leaf 11543928876) (leaf 11678146606))))) :=
  ⟨⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 47 0 (by decide))⟩,⟨(jointC h 7 0 59 0 (by decide)),⟨(jointC h 7 0 61 0 (by decide)),(jointC h 7 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 0 11 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩,⟨(jointC h 8 1 19 0 (by decide)),⟨(jointC h 8 1 21 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 548883) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 14362001427) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 16912638076))))) :=
  ⟨⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 0 32 0 (by decide)),⟨(jointC h 8 0 35 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 0 42 0 (by decide)),⟨(jointC h 8 0 47 0 (by decide)),(jointC h 8 1 47 0 (by decide))⟩⟩,⟨(jointC h 8 0 59 0 (by decide)),⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17046683667) (leaf 17046855806)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))) :=
  ⟨⟨⟨(jointC h 8 0 62 0 (by decide)),(jointC h 8 1 62 0 (by decide))⟩,⟨(jointC h 11 0 16 1 (by decide)),⟨(jointC h 11 0 19 0 (by decide)),(jointC h 11 0 21 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩,⟨(jointC h 11 0 32 0 (by decide)),⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113259898847256) (leaf 117657945423896)) (.fork (leaf 123155503644696) (.fork (leaf 136349643374616) (leaf 138548666662936)))) (.fork (.fork (leaf 139648178307096) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 13422362659))))) :=
  ⟨⟨⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩,⟨(jointC h 11 0 47 0 (by decide)),⟨(jointC h 11 0 59 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 62 0 (by decide)),⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 16912449571) (leaf 16912769148))))) :=
  ⟨⟨⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 1 38 0 (by decide)),⟨(jointC h 16 0 42 0 (by decide)),(jointC h 16 1 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 47 0 (by decide)),⟨(jointC h 16 1 47 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩⟩,⟨(jointC h 16 1 59 0 (by decide)),⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17046683683) (leaf 17046986878)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096))) (.fork (leaf 117659019165736) (.fork (leaf 123156577386536) (leaf 136350717116456))))) :=
  ⟨⟨⟨(jointC h 16 0 62 0 (by decide)),(jointC h 16 1 62 0 (by decide))⟩,⟨(jointC h 19 0 25 0 (by decide)),⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 32 1 (by decide)),⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩⟩,⟨(jointC h 19 0 42 0 (by decide)),⟨(jointC h 19 0 47 0 (by decide)),(jointC h 19 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138549740404776) (leaf 139649252048936)) (.fork (leaf 100067101294636) (.fork (leaf 113261241024556) (leaf 123156845821996)))) (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 139649520484396) (.fork (leaf 100067235512366) (leaf 11677491246))))) :=
  ⟨⟨⟨(jointC h 19 0 61 0 (by decide)),(jointC h 19 0 62 0 (by decide))⟩,⟨(jointC h 21 0 26 0 (by decide)),⟨(jointC h 21 0 38 0 (by decide)),(jointC h 21 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 21 0 59 0 (by decide)),(jointC h 21 0 61 0 (by decide))⟩,⟨(jointC h 21 0 62 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 113261375242286) (.fork (leaf 117659421818926) (leaf 123156980039726)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (leaf 100067638165556) (.fork (leaf 12080144436) (leaf 13087703092))))) :=
  ⟨⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 59 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 22 0 62 0 (by decide))⟩⟩,⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 136351522422836)))) (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))) :=
  ⟨⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 25 0 47 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 25 0 62 0 (by decide))⟩,⟨(jointC h 26 0 32 0 (by decide)),⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113261912113206) (leaf 117659958689846)) (.fork (leaf 123157516910646) (.fork (leaf 136351656640566) (leaf 138550679928886)))) (.fork (.fork (leaf 139650191573046) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14362001475))))) :=
  ⟨⟨⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩,⟨(jointC h 26 0 47 0 (by decide)),⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 62 0 (by decide)),⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14362894422) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 17046683715) (.fork (leaf 17047249022) (leaf 113263120072776))))) :=
  ⟨⟨⟨(jointC h 32 1 42 0 (by decide)),(jointC h 32 0 47 0 (by decide))⟩,⟨(jointC h 32 1 47 0 (by decide)),⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 32 0 62 0 (by decide)),⟨(jointC h 32 1 62 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117661166649416) (leaf 123158724870216)) (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 139651399532616)))) (.fork (.fork (leaf 117661569302606) (.fork (leaf 123159127523406) (leaf 136353267253326))) (.fork (leaf 138552290541646) (.fork (leaf 139651802185806) (leaf 123159664394326))))) :=
  ⟨⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 47 0 (by decide))⟩,⟨(jointC h 35 0 59 0 (by decide)),⟨(jointC h 35 0 61 0 (by decide)),(jointC h 35 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 42 0 (by decide)),⟨(jointC h 38 0 47 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩⟩,⟨(jointC h 38 0 61 0 (by decide)),⟨(jointC h 38 0 62 0 (by decide)),(jointC h 42 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138552827412566) (leaf 139652339056726)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376)))) (.fork (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596))) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2465803))))) :=
  ⟨⟨⟨(jointC h 42 0 61 0 (by decide)),(jointC h 42 0 62 0 (by decide))⟩,⟨(jointC h 47 0 59 0 (by decide)),⟨(jointC h 47 0 61 0 (by decide)),(jointC h 47 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 59 0 61 0 (by decide)),⟨(jointC h 59 0 62 0 (by decide)),(jointC h 61 0 62 0 (by decide))⟩⟩,⟨(endpointC h 4 0 19 0 (by decide)),⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2531339) (leaf 3088395)) (.fork (leaf 3121163) (.fork (leaf 3121291) (leaf 3285003)))) (.fork (.fork (leaf 3285131) (.fork (leaf 3481739) (leaf 3580043))) (.fork (leaf 3596427) (.fork (leaf 3678347) (leaf 3743883))))) :=
  ⟨⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 0 61 0 (by decide)),⟨(endpointC h 4 1 61 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩,⟨(endpointC h 4 1 26 1 (by decide)),⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940363) (leaf 3940491)) (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 4137099)))) (.fork (.fork (leaf 4169867) (leaf 4186251)) (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 20200947728))))) :=
  ⟨⟨⟨(endpointC h 4 0 47 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩,⟨(endpointC h 4 0 55 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 61 1 (by decide)),(endpointC h 4 1 62 1 (by decide))⟩,⟨(endpointC h 7 0 11 0 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 21 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301221392) (leaf 25569656848)) (.fork (leaf 26911834128) (.fork (leaf 28522446864) (leaf 30669930512)))) (.fork (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 33891155984))) (.fork (leaf 34159591440) (.fork (leaf 34293809168) (leaf 2301971))))) :=
  ⟨⟨⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 61 0 (by decide))⟩,⟨(endpointC h 7 0 7 1 (by decide)),⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 47 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩,⟨(endpointC h 7 0 61 1 (by decide)),⟨(endpointC h 7 0 62 1 (by decide)),(endpointC h 8 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2302099) (leaf 2433043)) (.fork (leaf 2433171) (.fork (leaf 2465811) (leaf 2482323)))) (.fork (.fork (leaf 2531347) (leaf 2531475)) (.fork (leaf 2793491) (.fork (leaf 3088403) (leaf 3088531))))) :=
  ⟨⟨⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 0 19 0 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),⟨(endpointC h 8 0 21 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 25 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩,⟨(endpointC h 8 0 41 0 (by decide)),⟨(endpointC h 8 0 59 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3121171) (leaf 3121299)) (.fork (leaf 3285011) (.fork (leaf 3285139) (leaf 3481747)))) (.fork (.fork (leaf 3514515) (.fork (leaf 3580051) (leaf 3596435))) (.fork (leaf 3940499) (.fork (leaf 4071443) (leaf 4071571))))) :=
  ⟨⟨⟨(endpointC h 8 0 61 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩,⟨(endpointC h 8 0 7 1 (by decide)),⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 21 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩,⟨(endpointC h 8 1 47 1 (by decide)),⟨(endpointC h 8 0 55 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4169875) (leaf 19932577816)) (.fork (leaf 20201013272) (.fork (leaf 25301286936) (leaf 25569722392)))) (.fork (.fork (leaf 26911899672) (leaf 28522512408)) (.fork (leaf 29462036504) (.fork (leaf 30133125144) (leaf 30669996056))))) :=
  ⟨⟨⟨(endpointC h 8 1 61 1 (by decide)),(endpointC h 11 0 19 0 (by decide))⟩,⟨(endpointC h 11 0 21 0 (by decide)),⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 19 1 (by decide))⟩,⟨(endpointC h 11 0 26 1 (by decide)),⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280608792) (leaf 33354350616)) (.fork (leaf 33891221528) (.fork (leaf 34159656984) (leaf 34293874712)))) (.fork (.fork (leaf 2301987) (.fork (leaf 2433059) (leaf 2433187))) (.fork (leaf 2465827) (.fork (leaf 2531363) (leaf 2531491))))) :=
  ⟨⟨⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩,⟨(endpointC h 11 0 59 1 (by decide)),⟨(endpointC h 11 0 61 1 (by decide)),(endpointC h 11 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 11 0 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩,⟨(endpointC h 16 0 21 0 (by decide)),⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 1 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3088419) (leaf 3088547)) (.fork (leaf 3121187) (.fork (leaf 3121315) (leaf 3285027)))) (.fork (.fork (leaf 3285155) (.fork (leaf 3481763) (leaf 3580067))) (.fork (leaf 3596451) (.fork (leaf 3678371) (leaf 3743907))))) :=
  ⟨⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩,⟨(endpointC h 16 0 61 0 (by decide)),⟨(endpointC h 16 1 61 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩,⟨(endpointC h 16 1 26 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 4137123) (leaf 4169891)))) (.fork (.fork (leaf 4186275) (.fork (leaf 18858967080) (leaf 20738015272))) (.fork (leaf 25301418024) (.fork (leaf 25569853480) (leaf 26912030760))))) :=
  ⟨⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 62 1 (by decide)),⟨(endpointC h 19 0 11 0 (by decide)),(endpointC h 19 0 25 0 (by decide))⟩⟩,⟨(endpointC h 19 0 59 0 (by decide)),⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29327949864) (leaf 29462167592)) (.fork (leaf 30133256232) (.fork (leaf 32280739880) (leaf 33354481704)))) (.fork (.fork (leaf 33891352616) (leaf 34294005800)) (.fork (leaf 25301450796) (.fork (leaf 32280772652) (leaf 33354514476))))) :=
  ⟨⟨⟨(endpointC h 19 0 25 1 (by decide)),(endpointC h 19 0 26 1 (by decide))⟩,⟨(endpointC h 19 0 31 1 (by decide)),⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 19 0 62 1 (by decide))⟩,⟨(endpointC h 21 0 59 0 (by decide)),⟨(endpointC h 21 0 47 1 (by decide)),(endpointC h 21 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34294038572) (leaf 19932758062)) (.fork (leaf 25301467182) (.fork (leaf 25569902638) (leaf 26912079918)))) (.fork (.fork (leaf 32280789038) (.fork (leaf 33354530862) (leaf 19932807220))) (.fork (leaf 25301516340) (.fork (leaf 25569951796) (leaf 26912129076))))) :=
  ⟨⟨⟨(endpointC h 21 0 62 1 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩,⟨(endpointC h 22 0 59 0 (by decide)),⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 47 1 (by decide)),⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩,⟨(endpointC h 25 0 59 0 (by decide)),⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30670225460) (leaf 32280838196)) (.fork (leaf 33354580020) (.fork (leaf 34294104116) (leaf 19932823606)))) (.fork (.fork (leaf 20738129974) (leaf 25301532726)) (.fork (leaf 25569968182) (.fork (leaf 26912145462) (leaf 30670241846))))) :=
  ⟨⟨⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 25 0 62 1 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 25 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩,⟨(endpointC h 26 0 61 0 (by decide)),⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2465859)))) (.fork (.fork (leaf 2465987) (.fork (leaf 2531395) (leaf 2531523))) (.fork (leaf 2695235) (.fork (leaf 2793539) (leaf 2809923))))) :=
  ⟨⟨⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 21 0 (by decide)),⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 1 25 0 (by decide))⟩⟩,⟨(endpointC h 32 0 35 0 (by decide)),⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3088451) (leaf 3088579)) (.fork (leaf 3121219) (.fork (leaf 3121347) (leaf 3285059)))) (.fork (.fork (leaf 3285187) (leaf 3481795)) (.fork (leaf 3580099) (.fork (leaf 3596483) (leaf 3678275))))) :=
  ⟨⟨⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 59 0 (by decide))⟩,⟨(endpointC h 32 0 61 0 (by decide)),⟨(endpointC h 32 1 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),⟨(endpointC h 32 1 26 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (.fork (leaf 4137027) (leaf 4137155))) (.fork (leaf 4169923) (.fork (leaf 4186179) (leaf 4186307))))) :=
  ⟨⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),⟨(endpointC h 32 0 59 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩,⟨(endpointC h 32 1 61 1 (by decide)),⟨(endpointC h 32 0 62 1 (by decide)),(endpointC h 32 1 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19932971080) (leaf 20201406536)) (.fork (leaf 20738277448) (.fork (leaf 25301680200) (leaf 25570115656)))) (.fork (.fork (leaf 26912292936) (.fork (leaf 28522905672) (leaf 28925558856))) (.fork (leaf 29462429768) (.fork (leaf 30133518408) (leaf 32281002056))))) :=
  ⟨⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 21 0 (by decide))⟩,⟨(endpointC h 35 0 25 0 (by decide)),⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 7 1 (by decide)),⟨(endpointC h 35 0 19 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩⟩,⟨(endpointC h 35 0 26 1 (by decide)),⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354743880) (leaf 33891614792)) (.fork (leaf 34294267976) (.fork (leaf 18859278414) (leaf 19933020238)))) (.fork (.fork (leaf 20738326606) (.fork (leaf 21543632974) (leaf 22080503886))) (.fork (leaf 25301729358) (.fork (leaf 25570164814) (leaf 26912342094))))) :=
  ⟨⟨⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩,⟨(endpointC h 35 0 62 1 (by decide)),⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 25 0 (by decide)),⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩,⟨(endpointC h 38 0 59 0 (by decide)),⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29462478926) (leaf 30133567566)) (.fork (leaf 30938873934) (.fork (leaf 32281051214) (leaf 33354793038)))) (.fork (.fork (leaf 34160099406) (leaf 18859343958)) (.fork (leaf 19933085782) (.fork (leaf 20201521238) (leaf 20738392150))))) :=
  ⟨⟨⟨(endpointC h 38 0 26 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩,⟨(endpointC h 38 0 37 1 (by decide)),⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 42 0 11 0 (by decide))⟩,⟨(endpointC h 42 0 19 0 (by decide)),⟨(endpointC h 42 0 21 0 (by decide)),(endpointC h 42 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301794902) (leaf 25570230358)) (.fork (leaf 26912407638) (.fork (leaf 28523020374) (leaf 29462544470)))) (.fork (.fork (leaf 32281116758) (.fork (leaf 33354858582) (leaf 33891729494))) (.fork (leaf 34294382678) (.fork (leaf 18859425888) (leaf 19933167712))))) :=
  ⟨⟨⟨(endpointC h 42 0 59 0 (by decide)),(endpointC h 42 0 61 0 (by decide))⟩,⟨(endpointC h 42 0 7 1 (by decide)),⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 26 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 47 1 (by decide)),⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 42 0 59 1 (by decide))⟩⟩,⟨(endpointC h 42 0 62 1 (by decide)),⟨(endpointC h 47 0 11 0 (by decide)),(endpointC h 47 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20201603168) (leaf 20738474080)) (.fork (leaf 21543780448) (.fork (leaf 25301876832) (leaf 25570312288)))) (.fork (.fork (leaf 26912489568) (leaf 28523102304)) (.fork (leaf 29328408672) (.fork (leaf 29462626400) (leaf 30133715040))))) :=
  ⟨⟨⟨(endpointC h 47 0 21 0 (by decide)),(endpointC h 47 0 25 0 (by decide))⟩,⟨(endpointC h 47 0 31 0 (by decide)),⟨(endpointC h 47 0 59 0 (by decide)),(endpointC h 47 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 7 1 (by decide)),(endpointC h 47 0 19 1 (by decide))⟩,⟨(endpointC h 47 0 25 1 (by decide)),⟨(endpointC h 47 0 26 1 (by decide)),(endpointC h 47 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30670585952) (leaf 33354940512)) (.fork (leaf 33891811424) (.fork (leaf 34160246880) (leaf 34294464608)))) (.fork (.fork (leaf 18859622520) (.fork (leaf 19933364344) (leaf 20201799800))) (.fork (leaf 20738670712) (.fork (leaf 25570508920) (leaf 26912686200))))) :=
  ⟨⟨⟨(endpointC h 47 0 35 1 (by decide)),(endpointC h 47 0 55 1 (by decide))⟩,⟨(endpointC h 47 0 59 1 (by decide)),⟨(endpointC h 47 0 61 1 (by decide)),(endpointC h 47 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 11 0 (by decide)),⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 21 0 (by decide))⟩⟩,⟨(endpointC h 59 0 25 0 (by decide)),⟨(endpointC h 59 0 61 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28523298936) (leaf 28925952120)) (.fork (leaf 29462823032) (.fork (leaf 30133911672) (leaf 31610306680)))) (.fork (.fork (leaf 32281395320) (leaf 33355137144)) (.fork (leaf 34160443512) (.fork (leaf 34294661240) (leaf 18859655292))))) :=
  ⟨⟨⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩,⟨(endpointC h 59 0 26 1 (by decide)),⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 42 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩,⟨(endpointC h 59 0 61 1 (by decide)),⟨(endpointC h 59 0 62 1 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19933397116) (leaf 22080880764)) (.fork (leaf 25302106236) (.fork (leaf 25570541692) (leaf 26912718972)))) (.fork (.fork (leaf 29328638076) (.fork (leaf 29462855804) (leaf 31073468540))) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))) :=
  ⟨⟨⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),⟨(endpointC h 61 0 61 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 25 1 (by decide)),⟨(endpointC h 61 0 26 1 (by decide)),(endpointC h 61 0 38 1 (by decide))⟩⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34294694012) (leaf 18859671678)) (.fork (leaf 19933413502) (.fork (leaf 20201848958) (leaf 20738719870)))) (.fork (.fork (leaf 21544026238) (.fork (leaf 22080897150) (leaf 23020421246))) (.fork (leaf 25302122622) (.fork (leaf 25570558078) (leaf 26912735358))))) :=
  ⟨⟨⟨(endpointC h 61 0 62 1 (by decide)),(endpointC h 62 0 11 0 (by decide))⟩,⟨(endpointC h 62 0 19 0 (by decide)),⟨(endpointC h 62 0 21 0 (by decide)),(endpointC h 62 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 31 0 (by decide)),⟨(endpointC h 62 0 35 0 (by decide)),(endpointC h 62 0 42 0 (by decide))⟩⟩,⟨(endpointC h 62 0 59 0 (by decide)),⟨(endpointC h 62 0 61 0 (by decide)),(endpointC h 62 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28523348094) (leaf 28791783550)) (.fork (leaf 29462872190) (.fork (leaf 30133960830) (leaf 30670831742)))) (.fork (.fork (leaf 30939267198) (.fork (leaf 31073484926) (leaf 32281444478))) (.fork (leaf 33355186302) (.fork (leaf 33892057214) (leaf 34160492670))))) :=
  ⟨⟨⟨(endpointC h 62 0 19 1 (by decide)),(endpointC h 62 0 21 1 (by decide))⟩,⟨(endpointC h 62 0 26 1 (by decide)),⟨(endpointC h 62 0 31 1 (by decide)),(endpointC h 62 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 37 1 (by decide)),⟨(endpointC h 62 0 38 1 (by decide)),(endpointC h 62 0 47 1 (by decide))⟩⟩,⟨(endpointC h 62 0 55 1 (by decide)),⟨(endpointC h 62 0 59 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 11545476112387) (leaf 11545744547843)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 643768717489364360317315907589) (leaf 4227333)))))) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4309253)) (.fork (leaf 4342021) (.fork (leaf 21441080778755) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4342023) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (leaf 57729259741193) (.fork (leaf 14844279480323) (leaf 23641312026627))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24740957888517) (leaf 663578176264681548157429039108)) (.fork (leaf 4342029) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 64327134912533) (.fork (leaf 47830836387863) (leaf 47830433718279)))) (.fork (.fork (leaf 688339999733990172990103502854) (.fork (leaf 4210967) (leaf 13745439023113))) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)))))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4342041)))) (.fork (.fork (leaf 85216110829595) (leaf 85218258313243)) (.fork (leaf 85218258542619) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 15944730714125)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 35736342749209) (leaf 35736342732825))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 723006552590849306451524206596) (.fork (leaf 4309285) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 727958917284696619459446849542)) (.fork (leaf 4210983) (.fork (leaf 57727112224777) (leaf 92915779313701)))) (.fork (.fork (leaf 732911281978543932467369508872) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)))))) (.fork (.fork (.fork (.fork (leaf 732891937394506634678946267144) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 58827026571307) (leaf 742816011366238556284191539212)) (.fork (leaf 742816011366238554634722770956) (.fork (leaf 742816011366238556284191588364) (leaf 742816011366238556284191588388))))) (.fork (.fork (.fork (leaf 742816009595297080363077369868) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293)))) (.fork (.fork (leaf 4374829) (.fork (leaf 747768376060085868192602570766) (leaf 747768374289135386171611070478))) (.fork (leaf 4210991) (.fork (leaf 35737416622125) (leaf 35737416622121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737416605737) (leaf 757673105447744466510940487698)) (.fork (leaf 4243763) (.fork (leaf 4325683) (leaf 4358451)))) (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4325685) (leaf 4358453)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))))) (.fork (.fork (.fork (.fork (leaf 32439015923739) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 35738222026805) (leaf 35738222026797)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 68723839311925) (leaf 68723839311917))) (.fork (leaf 35738356244527) (.fork (leaf 35738356146207) (leaf 106107234672701))))) (.fork (.fork (.fork (leaf 106107234672697) (leaf 106107234672673)) (.fork (leaf 106111529656383) (.fork (leaf 106107234656313) (leaf 106107234656289)))) (.fork (.fork (leaf 106111529656381) (.fork (leaf 106107234623521) (leaf 106111529656377))) (.fork (leaf 106107234557985) (.fork (leaf 106111529656369) (leaf 106111529656353))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 4292929)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54431396159491) (leaf 46734143692805)) (.fork (leaf 48933972287557) (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366))))) (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))) (.fork (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (leaf 66527500640329) (.fork (leaf 4309321) (leaf 4342089)))))) (.fork (.fork (.fork (.fork (leaf 831958574674898568059919368208) (leaf 4260177)) (.fork (leaf 4309329) (.fork (leaf 4342097) (leaf 50033618231379)))) (.fork (.fork (leaf 63227757764691) (leaf 836910939368709853920291733522)) (.fork (leaf 48934106603603) (.fork (leaf 4243795) (leaf 46734814781461))))) (.fork (.fork (.fork (leaf 64327135043605) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062539150880236142612) (.fork (leaf 841863304062557166928214507540) (leaf 841863303177095435342177665044)))) (.fork (.fork (leaf 841863304062557166928214507588) (.fork (leaf 66528305946709) (leaf 68727329235029))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47834326425623) (leaf 65426781003799)) (.fork (leaf 65426780905495) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 66528440164439) (leaf 4211031))))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (leaf 66526426767385) (.fork (leaf 68725718605909) (leaf 68725718556701)))))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 124801482776643)) (.fork (leaf 124802288083011) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 66527500755017)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633))) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61030076801067) (leaf 67627146567723)) (.fork (leaf 68726792478765) (.fork (leaf 4334095) (leaf 67627817787491)))) (.fork (.fork (leaf 64329148555315) (leaf 67627952005219)) (.fork (leaf 65428660183091) (.fork (leaf 63228563054643) (leaf 66528440393843))))) (.fork (.fork (.fork (leaf 68727597867123) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 921101138278652443468940214324) (leaf 4276597))) (.fork (leaf 926053502972486242928262037558) (.fork (leaf 926053502972490749277473914934) (leaf 4211063)))))) (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4325751)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 137997098901619)))) (.fork (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563))) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4235779)))) (.fork (.fork (leaf 70926889590849) (leaf 74225961426947)) (.fork (leaf 89619258433539) (.fork (leaf 107211444477955) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4571523) (leaf 4596271)))))) (.fork (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108312969388163) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4505989) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 109412615250051) (.fork (leaf 92918464454791) (leaf 110510650499207)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481)))) (.fork (.fork (leaf 970605443289509502063450554376) (leaf 970605443289509502063450570760)) (.fork (leaf 970605443289509498214958530568) (.fork (leaf 4424073) (leaf 4456841))))) (.fork (.fork (.fork (leaf 4505993) (leaf 4538761)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 114912723607693)))))) (.fork (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))) (.fork (.fork (.fork (leaf 4505999) (leaf 4538767)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (leaf 990414902064898750246649168008) (.fork (leaf 4424081) (leaf 4456849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 99516339626117) (.fork (leaf 1000319631452539333066965942292) (leaf 1000319630567095617528907464724))))) (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4522389) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (.fork (leaf 1005271995260933923337441165334) (leaf 1005262323854377006304043515926))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))))) (.fork (.fork (.fork (.fork (leaf 4522391) (leaf 87421711769627)) (.fork (leaf 102815008776219) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 121508719730843)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4571549) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 1025081454921766890906921844766)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538783) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454609) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))) (.fork (.fork (leaf 1039938548413040041170150916132) (.fork (leaf 1039938548117874121592288608292) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4506021)))))) (.fork (.fork (.fork (.fork (leaf 4555173) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 100617059360903) (leaf 1044890913106887354177939357734)) (.fork (leaf 1044890913106860332580175134758) (.fork (leaf 1044890912811712427400822308902) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4506023) (.fork (leaf 4555175) (leaf 92919941079177)))) (.fork (.fork (leaf 128104447402121) (.fork (leaf 128104447402025) (leaf 128104447385737))) (.fork (leaf 92919806631977) (.fork (leaf 128105521160329) (leaf 128104447156265))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 1049843277800734667185996464264) (leaf 4424105)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (leaf 4571561) (leaf 130303739076749)) (.fork (leaf 1059748007188411278802929418284) (.fork (leaf 1059748007188411278803332268076) (leaf 1059748007188411278803332268172)))) (.fork (.fork (leaf 4440493) (.fork (leaf 96218744414351) (leaf 131403384971407))) (.fork (leaf 131403384938639) (.fork (leaf 1064700371882249584611597336622) (leaf 4407727)))))) (.fork (.fork (.fork (.fork (leaf 4506031) (leaf 106114751783081)) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905))) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 102816619602099))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506)) (.fork (leaf 4522419) (.fork (leaf 103915996995749) (leaf 134702859460787)))) (.fork (.fork (leaf 134702322573477) (.fork (leaf 134702859460773) (leaf 1079557465668652625654730358836))) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 105015642841239)))) (.fork (.fork (leaf 135801968418983) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))))) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4522423)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136902151184553)))))) (.fork (.fork (.fork (.fork (leaf 103916399648923) (leaf 138001394393243)) (.fork (leaf 106115557187765) (.fork (leaf 106115557187757) (leaf 139101174472891)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 1099366924185760434108920725564)) (.fork (leaf 4424125) (.fork (leaf 4489661) (leaf 4522429)))) (.fork (.fork (leaf 4555197) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (leaf 140200686117051) (.fork (leaf 106115691372719) (leaf 106115691372703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 106115691421761)))) (.fork (.fork (leaf 106115691388993) (leaf 106115691323457)) (.fork (leaf 106115691192385) (.fork (leaf 141300197744705) (leaf 106115557171265))))) (.fork (.fork (.fork (leaf 106115557105729) (leaf 106115556974657)) (.fork (leaf 141300197728321) (.fork (leaf 106115288670273) (leaf 106115288539201)))) (.fork (.fork (leaf 141300197695553) (.fork (leaf 106114751668289) (leaf 141300197630017))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 4424129) (leaf 4456897)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (leaf 4440517) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 118211393151111) (leaf 1124119076801887445271303995462)))) (.fork (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 119311441666247) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4506055) (leaf 4587975)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110514274377801) (leaf 119310502109321)) (.fork (leaf 128107668906121) (.fork (leaf 128107668906057) (leaf 119310501617737)))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) (.fork (.fork (.fork (leaf 1129071441495734758279361364104) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 130306960629963))) (.fork (leaf 130305886871693) (.fork (leaf 130306960629957) (leaf 121509793800333)))))) (.fork (.fork (.fork (.fork (leaf 130305886822541) (leaf 130306960629901)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))) (.fork (.fork (leaf 123709890896077) (leaf 132507057660109)) (.fork (leaf 4440525) (.fork (leaf 4538829) (leaf 131406606491847))))) (.fork (.fork (.fork (leaf 122609439662223) (leaf 131405532684431)) (.fork (leaf 131406606491791) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535060736335292688089166)))) (.fork (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 4407759) (leaf 4506063))) (.fork (leaf 4587983) (.fork (leaf 123709085573325) (leaf 132505178595533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912858316945) (leaf 123709085573321)) (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 123709085573265)))) (.fork (.fork (leaf 132505178595473) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741))))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (.fork (leaf 1153833264669796396540917596242) (leaf 4587987))) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 1163737994057486516208356474966)))))) (.fork (.fork (.fork (.fork (leaf 123710025179351) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622394969) (.fork (leaf 1168690358493065901385463300184) (leaf 4424153))) (.fork (leaf 4456921) (.fork (leaf 4473305) (leaf 4522457))))) (.fork (.fork (.fork (leaf 4538841) (leaf 4587993)) (.fork (leaf 122610379350171) (.fork (leaf 138003542139035) (leaf 122610245001371)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 123709890977997))) (.fork (leaf 139103322218715) (.fork (leaf 139103322218701) (leaf 123709890863261))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890863197) (leaf 139103322218653)) (.fork (leaf 139103053652125) (.fork (leaf 123710025195727) (leaf 140202833862875)))) (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699612375) (leaf 140202699579599)) (.fork (leaf 140202699579551) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4587999) (leaf 123710025212121))) (.fork (leaf 123710025212113) (.fork (leaf 123709890961617) (leaf 123709890961569)))))) (.fork (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4563499))))) (.fork (.fork (.fork (leaf 133605898084451) (leaf 133605897822307)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 131407277777123)))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 128108608430249)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 136904835899593) (.fork (leaf 128108474212521) (leaf 136905372803273)))))) (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 1208304440340565946931072008296) (leaf 4473321)))) (.fork (.fork (leaf 4555241) (leaf 131407546245347)) (.fork (leaf 138004616012003) (.fork (leaf 130307900334283) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 131407411962059) (leaf 139104396091627)) (.fork (leaf 132507057873101) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (leaf 132507057627245) (.fork (leaf 139104127393965) (leaf 140203907735787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 1223161534422098876556561989742) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4456943) (leaf 4489711)) (.fork (leaf 132507192107241) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (leaf 1228113899115955198964373520560) (.fork (leaf 4424177) (leaf 4456945)))))) (.fork (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 134706483716275) (.fork (leaf 138005287166179) (leaf 135805995344051))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576181) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 1238016210652010589123188785268) (leaf 1238015001726190974494014079092))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4522485))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204444672243) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (leaf 136905775308983)) (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 136905775456473) (.fork (leaf 136905775456441) (leaf 136905641238745)))) (.fork (.fork (leaf 136904835801273) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 4424185)))))) (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4497955) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4588025) (.fork (leaf 140204713140467) (leaf 140204713140459))) (.fork (leaf 140204713140443) (.fork (leaf 140204713140411) (leaf 140204713140347))))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 140204578857179) (leaf 140204578857147)))) (.fork (.fork (leaf 140204578857083) (.fork (leaf 140204578791643) (leaf 140204578791611))) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 1257824460501553204927940493436)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4465183)))) (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 141304358985967) (.fork (leaf 140204578889967) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204310388959)) (.fork (leaf 140204310257855) (.fork (leaf 140203773386943) (leaf 1262776220732490710621275799678)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4432411) (leaf 4456959))) (.fork (leaf 141304359002305) (.fork (leaf 141304358969537) (leaf 141304358904001)))))) (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313))))) (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))) (.fork (.fork (leaf 1302559) (.fork (leaf 1318945) (leaf 1351717))) (.fork (leaf 1368103) (.fork (leaf 1433647) (leaf 1450033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1466419) (leaf 1482805)) (.fork (leaf 1515577) (.fork (leaf 1531963) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1712209) (leaf 1728595))))) (.fork (.fork (.fork (leaf 1761367) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1892455)))) (.fork (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1941613))) (.fork (leaf 1957999) (.fork (leaf 1990771) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 95119097569321)))) (.fork (.fork (leaf 110512260587561) (.fork (leaf 138000051691561) (leaf 110512529023021))) (.fork (leaf 138000320127021) (.fork (leaf 138002199175241) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 10201686040)) (.fork (leaf 11275427880) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 548875))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13825064971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362001419) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 16643981323) (leaf 16912449547)))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016))))) (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664225296))) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336)))))) (.fork (.fork (.fork (.fork (leaf 117657408552976) (leaf 123154966773776)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 139647641436176)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 11275493416) (.fork (leaf 11543928876) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 548883) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 14362001427) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 16912638076))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17046683667) (leaf 17046855806)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))) (.fork (.fork (.fork (leaf 113259898847256) (leaf 117657945423896)) (.fork (leaf 123155503644696) (.fork (leaf 136349643374616) (leaf 138548666662936)))) (.fork (.fork (leaf 139648178307096) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 16912449571) (leaf 16912769148))))) (.fork (.fork (.fork (leaf 17046683683) (leaf 17046986878)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096))) (.fork (leaf 117659019165736) (.fork (leaf 123156577386536) (leaf 136350717116456)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138549740404776) (leaf 139649252048936)) (.fork (leaf 100067101294636) (.fork (leaf 113261241024556) (leaf 123156845821996)))) (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 139649520484396) (.fork (leaf 100067235512366) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 113261375242286) (.fork (leaf 117659421818926) (leaf 123156980039726)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (leaf 100067638165556) (.fork (leaf 12080144436) (leaf 13087703092)))))) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 136351522422836)))) (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 117659958689846)) (.fork (leaf 123157516910646) (.fork (leaf 136351656640566) (leaf 138550679928886)))) (.fork (.fork (leaf 139650191573046) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14362001475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362894422) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 17046683715) (.fork (leaf 17047249022) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 123158724870216)) (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 139651399532616)))) (.fork (.fork (leaf 117661569302606) (.fork (leaf 123159127523406) (leaf 136353267253326))) (.fork (leaf 138552290541646) (.fork (leaf 139651802185806) (leaf 123159664394326)))))) (.fork (.fork (.fork (.fork (leaf 138552827412566) (leaf 139652339056726)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376)))) (.fork (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596))) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2465803))))) (.fork (.fork (.fork (leaf 2531339) (leaf 3088395)) (.fork (leaf 3121163) (.fork (leaf 3121291) (leaf 3285003)))) (.fork (.fork (leaf 3285131) (.fork (leaf 3481739) (leaf 3580043))) (.fork (leaf 3596427) (.fork (leaf 3678347) (leaf 3743883)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3940363) (leaf 3940491)) (.fork (leaf 4071435) (.fork (leaf 4071563) (leaf 4137099)))) (.fork (.fork (leaf 4169867) (leaf 4186251)) (.fork (leaf 18858770448) (.fork (leaf 19932512272) (leaf 20200947728))))) (.fork (.fork (.fork (leaf 25301221392) (leaf 25569656848)) (.fork (leaf 26911834128) (.fork (leaf 28522446864) (leaf 30669930512)))) (.fork (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 33891155984))) (.fork (leaf 34159591440) (.fork (leaf 34293809168) (leaf 2301971)))))) (.fork (.fork (.fork (.fork (leaf 2302099) (leaf 2433043)) (.fork (leaf 2433171) (.fork (leaf 2465811) (leaf 2482323)))) (.fork (.fork (leaf 2531347) (leaf 2531475)) (.fork (leaf 2793491) (.fork (leaf 3088403) (leaf 3088531))))) (.fork (.fork (.fork (leaf 3121171) (leaf 3121299)) (.fork (leaf 3285011) (.fork (leaf 3285139) (leaf 3481747)))) (.fork (.fork (leaf 3514515) (.fork (leaf 3580051) (leaf 3596435))) (.fork (leaf 3940499) (.fork (leaf 4071443) (leaf 4071571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4169875) (leaf 19932577816)) (.fork (leaf 20201013272) (.fork (leaf 25301286936) (leaf 25569722392)))) (.fork (.fork (leaf 26911899672) (leaf 28522512408)) (.fork (leaf 29462036504) (.fork (leaf 30133125144) (leaf 30669996056))))) (.fork (.fork (.fork (leaf 32280608792) (leaf 33354350616)) (.fork (leaf 33891221528) (.fork (leaf 34159656984) (leaf 34293874712)))) (.fork (.fork (leaf 2301987) (.fork (leaf 2433059) (leaf 2433187))) (.fork (leaf 2465827) (.fork (leaf 2531363) (leaf 2531491)))))) (.fork (.fork (.fork (.fork (leaf 3088419) (leaf 3088547)) (.fork (leaf 3121187) (.fork (leaf 3121315) (leaf 3285027)))) (.fork (.fork (leaf 3285155) (.fork (leaf 3481763) (leaf 3580067))) (.fork (leaf 3596451) (.fork (leaf 3678371) (leaf 3743907))))) (.fork (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 4137123) (leaf 4169891)))) (.fork (.fork (leaf 4186275) (.fork (leaf 18858967080) (leaf 20738015272))) (.fork (leaf 25301418024) (.fork (leaf 25569853480) (leaf 26912030760))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29327949864) (leaf 29462167592)) (.fork (leaf 30133256232) (.fork (leaf 32280739880) (leaf 33354481704)))) (.fork (.fork (leaf 33891352616) (leaf 34294005800)) (.fork (leaf 25301450796) (.fork (leaf 32280772652) (leaf 33354514476))))) (.fork (.fork (.fork (leaf 34294038572) (leaf 19932758062)) (.fork (leaf 25301467182) (.fork (leaf 25569902638) (leaf 26912079918)))) (.fork (.fork (leaf 32280789038) (.fork (leaf 33354530862) (leaf 19932807220))) (.fork (leaf 25301516340) (.fork (leaf 25569951796) (leaf 26912129076)))))) (.fork (.fork (.fork (.fork (leaf 30670225460) (leaf 32280838196)) (.fork (leaf 33354580020) (.fork (leaf 34294104116) (leaf 19932823606)))) (.fork (.fork (leaf 20738129974) (leaf 25301532726)) (.fork (leaf 25569968182) (.fork (leaf 26912145462) (leaf 30670241846))))) (.fork (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2465859)))) (.fork (.fork (leaf 2465987) (.fork (leaf 2531395) (leaf 2531523))) (.fork (leaf 2695235) (.fork (leaf 2793539) (leaf 2809923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3088451) (leaf 3088579)) (.fork (leaf 3121219) (.fork (leaf 3121347) (leaf 3285059)))) (.fork (.fork (leaf 3285187) (leaf 3481795)) (.fork (leaf 3580099) (.fork (leaf 3596483) (leaf 3678275))))) (.fork (.fork (.fork (leaf 3678403) (leaf 3743939)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491)))) (.fork (.fork (leaf 4071619) (.fork (leaf 4137027) (leaf 4137155))) (.fork (leaf 4169923) (.fork (leaf 4186179) (leaf 4186307)))))) (.fork (.fork (.fork (.fork (leaf 19932971080) (leaf 20201406536)) (.fork (leaf 20738277448) (.fork (leaf 25301680200) (leaf 25570115656)))) (.fork (.fork (leaf 26912292936) (.fork (leaf 28522905672) (leaf 28925558856))) (.fork (leaf 29462429768) (.fork (leaf 30133518408) (leaf 32281002056))))) (.fork (.fork (.fork (leaf 33354743880) (leaf 33891614792)) (.fork (leaf 34294267976) (.fork (leaf 18859278414) (leaf 19933020238)))) (.fork (.fork (leaf 20738326606) (.fork (leaf 21543632974) (leaf 22080503886))) (.fork (leaf 25301729358) (.fork (leaf 25570164814) (leaf 26912342094)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29462478926) (leaf 30133567566)) (.fork (leaf 30938873934) (.fork (leaf 32281051214) (leaf 33354793038)))) (.fork (.fork (leaf 34160099406) (leaf 18859343958)) (.fork (leaf 19933085782) (.fork (leaf 20201521238) (leaf 20738392150))))) (.fork (.fork (.fork (leaf 25301794902) (leaf 25570230358)) (.fork (leaf 26912407638) (.fork (leaf 28523020374) (leaf 29462544470)))) (.fork (.fork (leaf 32281116758) (.fork (leaf 33354858582) (leaf 33891729494))) (.fork (leaf 34294382678) (.fork (leaf 18859425888) (leaf 19933167712)))))) (.fork (.fork (.fork (.fork (leaf 20201603168) (leaf 20738474080)) (.fork (leaf 21543780448) (.fork (leaf 25301876832) (leaf 25570312288)))) (.fork (.fork (leaf 26912489568) (leaf 28523102304)) (.fork (leaf 29328408672) (.fork (leaf 29462626400) (leaf 30133715040))))) (.fork (.fork (.fork (leaf 30670585952) (leaf 33354940512)) (.fork (leaf 33891811424) (.fork (leaf 34160246880) (leaf 34294464608)))) (.fork (.fork (leaf 18859622520) (.fork (leaf 19933364344) (leaf 20201799800))) (.fork (leaf 20738670712) (.fork (leaf 25570508920) (leaf 26912686200))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28523298936) (leaf 28925952120)) (.fork (leaf 29462823032) (.fork (leaf 30133911672) (leaf 31610306680)))) (.fork (.fork (leaf 32281395320) (leaf 33355137144)) (.fork (leaf 34160443512) (.fork (leaf 34294661240) (leaf 18859655292))))) (.fork (.fork (.fork (leaf 19933397116) (leaf 22080880764)) (.fork (leaf 25302106236) (.fork (leaf 25570541692) (leaf 26912718972)))) (.fork (.fork (leaf 29328638076) (.fork (leaf 29462855804) (leaf 31073468540))) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828)))))) (.fork (.fork (.fork (.fork (leaf 34294694012) (leaf 18859671678)) (.fork (leaf 19933413502) (.fork (leaf 20201848958) (leaf 20738719870)))) (.fork (.fork (leaf 21544026238) (.fork (leaf 22080897150) (leaf 23020421246))) (.fork (leaf 25302122622) (.fork (leaf 25570558078) (leaf 26912735358))))) (.fork (.fork (.fork (leaf 28523348094) (leaf 28791783550)) (.fork (leaf 29462872190) (.fork (leaf 30133960830) (leaf 30670831742)))) (.fork (.fork (leaf 30939267198) (.fork (leaf 31073484926) (leaf 32281444478))) (.fork (leaf 33355186302) (.fork (leaf 33892057214) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [281815159173344405303521547842500169728,285803329859308732636102202275495612424,40648345780556591932503439260586177,42512821916204311943080085215842501,319035490701483669138864181300555681990,249914985269416724659593102111327424760,24016036961624486269438030772441343,1785934792839017557938628384321845416169733,334986145461851586930232759772161773834,186104251976621770942652866670885540111,334985658515652789990457702792176603410,24340595129364760496257937382445331,10397347780615468719630871670534841109873695134828451991828,43242988661935772078342186262139158,1633491618855266675556297331061085337686295,32886730854116157514563312765433374896712696566042,41657524977320113908159717963498964063937754140958,265862476172014914599720371986606067999,186104251976636278052704415003095339298,43162096766047774152942870219264291,281816538684217463692261211692680352038,145238757671,329669314667782341296265542130132848936,36997412993723310739679069849522474,35569520371000612753708,319035409274727554664651217962120778031,37930847710031327007026,139865002291,281815159094115033863545688605492252981,265863855385792035113829416911774421311,265863855316467392913848121517423464768,40891804034948983438035269082419523,18824324462786328761422470980047178,265862475864980392987137256747411444044,45110475893359959425771834543509841,138793423186,140940972371,484807885930895959371387220,18956766014729753182909083600838352734675013990,139867361639,265862476152207873676006382408867254632,17886460906318345687188853634374398122149548393,265862476033365630199739766799394673007,45515906152365159449172146427662705,43650142401897039155247632450916722,146314006899,43812540278438790198256112732475764,143085310325,3347527697054309484932488565112,28485105885198946079098,265862476152228425857607645678338052476,148458934654,145240330623,147384406402,4318229862674610502618921439621,265862476172035466486209758873743004039,18824324424095979590810715439763850,319035490404370804974719485047160705434,38944762012251705215302598703190427,265862476152228425414939831104837259676,42350800381901707335984980167823773,337644682622688420911639707092166513055,329669314529129430709121967186045833632,329669314647975301553125222643238703521,42918232394773811676058716882440612,265862394982955375893460911582316335531,2613538739826554216375616409903186559635884,284473939723086812436538625628543783341,249914984625692740376979467482219418030,260544914765501623202735288298351202736,265863855316467392913848121516618158513,265862475864986437616253342092771201459,329668097554835395487816211103621845429,329668097495405808464797269927268979126,265865153450082596620216333023775822263,3008968734408431786498036471778318761843455837023037073708478409407561904647836088,3008968734408310446989770066233914142787063860119830548187278560111987238069866937,26349307153878993383634795870526660274581206637744887326576309010729132000631203566011,28291976046104722629825180722663832338400350620052770991465297307650710500150866350524,2860754860184545718495313400634570389355785220619563550470995630452934041361977789,3038611509253238652419805631787115435942177902893240126544651075799608724059328958,2994147346986028353537152774495842427326814531663451038678864230800207665928081855,628007956956017079602022483199541206940849223322775417163993205752642697537864427595846592609176373937540394157347264,8511604211294166128119171949258762285736663386309311730604802706710105736753534164003931130696129,1022711928255837969904792417393994186201693822844076366908544508165114815447035679668238291394,8511596058176360618822963381917422626052185441058931442166539102178899329342857688998436586131907,462291451914437900620590976648446490723086944171836160018356924040163132707268,69726994908580746189397716024667526152619503133154766374228304662591488674153629739171552242895950277,1039013190816854823437308341027058730214810498921452425561297555914290330039958113248971592134,3050424501049698372594479272391,334986226591490000208748882253810766280,30911897677449162782012993228083674,365496502317630414250140647707221036966002553962181715449235561670457122361819,145237709276,184168743150449764029975468500158152892448000119264,145237971425,133428187619,147386044900,122688147941,146312434150,265862232723678548598829126245079847400,265863855356060921989595210821954703849,30507200271690417942902501638148587,149533659628,186107578935543724132006104037534732782,4991675297235271593199790232047,56226414581983599497720,30912303818500688910586557763949054,40891804031324567432697178978816511]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 66192630617593564701435844956369992581965562434119652278845424088159035766889414747137142663434380249458236296962815680270656822050053839039409453445411949980353904293488204456694454719873388407186755285739815927092009284264782956262919032708370646971476446300496581119293897138724719004899571101033506725790679091164339618793575339558699779958363017762358945099909965340076968933705003235714565138359674068128108011748817441075871195900775950577269646171104835461175616418726780172110538418859770327773580425556822789033820920766676272844616237870561335997328330283775610837474830088369950025992852321892763998604230471069157237312172931060511686046126554533764887263054075681389116132029484514555245781979560795740126678192779656937890304678531756364419244591643750678114269735219173114722177643843638198458223119508916335537001005042098968306946028689661728567407656501769223097201546780108894131532282269818832659653685793775490262883350730729903401708118469604568950098009611378462064764424968966821051710880582066910181846425693200332454109140903362928206906672061650385380666934192424609959051318833221368471873602830634421510733157122557056245507562038175550349032782660586489796913051509126684773345462439745839531094086680673172647036434887973113410866959518626695779036398100683310306039125842746708539271060472180108827336111843980269943184505187887419871973699100046287936120078758386845482787156549632213392206509208474397904578083386543009321966144527087457776035957598633042547596615489914380581677619381951242090121825806551662175671615221334069360904086467881284833197534987462753758880545793015695965633170236910562905190631928705471661280939558885452565972283395097258340133792792472289875834518152780289351626683229405551076400499505861465993272269620736832440748522927213911301487321669726001126030210233059296998967192003493975146267600491116747879107139046806435065699965593176077947287926043103655863328096699148208823604646519921044517991838469945276461989639788725833419187150735709590091875478714310448565624605640672916600792019022679063500772030122748595212284252470617170768160191698404638627776002022899463518202418776494427699647957656871837435257155494782137490424416283528796413063295877841811882386689551662392248033783192936248736370151639712663925539749621824647847257485580579912201368833649273787887756438184748662114196843398109550855162976057621849401965323138030200488394730394510812885471121771790295045566283647228229607047031704641112873350119096366541215113768664969046952383960397147332706664980992305097688894501442593252399990827203552016621309864367117303506070634466950041211313767528752451304031197325268090263300758326795738867532487641239371897892991606568055236310034598300240868025957181743143192971165312167934458467941249219330617985824785258719646334349447947359818404511132037436924249646827952147995692012034462424543674052651494789446973750391381339898474368094809070897118322362585488375946884607789342678365476652467375172401799647536352759113083846377868204391789041727665167788141162930668013351948430182412401629652402851403144465946055364880471048339376894056644862896153516030150379439256558496018158188903939877449709694827749438517302600541875509038226824476498275909073796521043440552094464769682358090242547647167612231243642564790937174934092235766157805674)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [40891804031324567594826765564154368,291121621600902208966333579933303640578,2776874275948862207846892953779184999535114,281815159094116242641683191685897785869,284473939604236106184404764054225555983,24826828186438632118836909507678739,196739374185465904240987789000708428310,146311647767,196739374185455022727911539234283033113,148457951770,329669314529127012709926804134576001565,281815159004983351034890149853662548513,4009412385418722377097137571920754435260223468502717945742414863811432287390143011,303082807254484882484119864774075093540,148459786789,319035490681676628510171989515533554214,4098340709952981215182440088407426748491534816725929898924718288329509570953613864,26612502229794678671862617197515306,2613536743550582246417854452628574393373229,147387617838,149533528623,3228670945582637651057015198256,148461097521,149534315058,303082807254484881893733980223261905460,2177945404152109054947954768107927327216181,24016036887874255726649669692133942,2700651024622608480868969384942470551835191,150606221882,45516262685145530513867681840501308,2891948832027248034652402881085,289791500574969112473224818263677047358,329669233399483760924209078747272843839,2177945403989849778118741404711951270416961,32453905637567794908869738300445250,265862475864986437616289366491743654468,150605435463,11285489357459730314209831646181023540432605775,4991675297234983329838289687121,30505982130226771147785024806064723,42837340469862738669863241236419160,43486615319706200879726026239840862,4061287241397215290400784571383847038102258407460177588141140457757497485039243876,4090930016241968236429218743546071142512695523534581572535241599263523246227067495,43812500659521239347676858829116008,44461537766838092801243170870268521,45110574874154946254809482911421034,44786056320496519528026326890844779,45434994447018386152554990564086382,138791064175,138790277744,138790802034,138791850611,138792374900,41944676733798531495709248820712053,41944914447302065171209562179834486,41945152189828673927506035142103671,139864740473,139864937082,139865985659,139866051196,42269195287456958222492404841288317,42269433000960491897992718200410750,42269670743487100654289191162679935,145236660864,145238495873,145239282306,145237447299,145236923012,145239806597,4009412385418897634851024770099954855383993454329970615451463460121952402960552582,43893531317140859200334999466349191,146311123592,146313745033,146311385738,146310599307,146312172173,4039055160263475323125571744082978539670660584577121930136516005317458048577966734,4039055160263650580879458942262178959794430570404374599845564601627978164148376207,44218049870799285927118155486925456,140937826961,140939793042,140938744467,140940841620,42594189297145527381072347183256213,142012093078,142011962008,142012224153,142013141658,142013403803,42918707850803954107855503203832476,143084917407,143086883488,143087145633,43242750948432238402841872903017122,144159707811,43567269502090665129625028923593380,147384930981,147384865446,147386569383,147385389736,147384996521,147384341162,147387093675,4068697935108228269154005916245202644081097700651525914530617146823483809765790380,44542568424457712653901311507501741,148457886382,148459721391,148458672816,148458607281,148458738354,148457689779,148459983541,44867086978116139380684467528078006,149531628215,149534053048,149531693753,149531431610,4127983484797734161210874260569650852901971932800333883318819429835535332141437628,4127983484797909418964761458748851273025741918627586553027868026146055447711847101,4157626259642487107239308432731874957312409048874737867712920571341561093329261246,4157626259642662364993195630911075377436179034701990537421969167652081208899670719,41864200768830801872999792976761536,42269848960903835281478738002481857,42918886068220688735045050043634370,43243404621879115461828206064210627,41945350216704183943947613135672004,43243424431337890851080237217977029,42513198258443458378993460449383110,136920868932116578407367478263638135495,148883921072444186920596501391635124936,168822341306323534442644873271630107337,44217594224227918884573400583508682,44866631331544772338139712624661195,44461220852975272587126889360790220,44217831937731452542039522345358029,45191407408165212963735842744898254,20771099043283620086169228714021583,44137058832097216925039268753052368,44461577385755643651822424773628625,44786095939414070378605580794204882,45110614493072497105388736814781139,20771099043283620086169228716380884,20771099043283620086169229522375381,20771118853951321331077884498940630,170157898077591785017688683494341284567,170159358411083247937959207696434467544,170156843362579415745898321648043168473,170161792300235686138410081366589772506,170161305522405198498319906632558711515,170157411299761297377598508760310223580,170156843362579415745898339242377220829,56432062001274157790599481896394297959173301239193085363365958082416349919,2297891165050670612877856215776,3216468158432494345729242757573294667399118888064837011316511258743814296200286945,367305753711966770812748592746376801982843730105351205286679493335884021371618,367305753711951958861055916288319597508186506362284002464267402357420316955363,28291976046104722751154813953200046679660643890465057275726010053603728131724262511332,31804799165710647363615147497198309,30506655569610208934435771281085158,365496502317630414250140719542949515054542789509698613119978543798853474718439,16876707997218406375844691342529256,34076795542902018729905407094002409,3327718239459457803828832244458,4991683760158820860556136420075,4991683760158820886948710453996,4991683760158784831759117456109,4991683760158820886944415486702,4734189810298395324043813130991,4654951976229946064833425904368,3763492480381300689683561190129,40891863459698680045194428683129586,3684259481425906158219732587251,4318229862674610502622679536372,4318162162238362223233834029813,4318229862674610502622680060662,4318229862084260642467617575671,3704068939906147500674023887608,3704068939758483449699226030841,40891804018024022215632043527377658,2990996125904086208418188563197,34888101789465364865018655418028798,279156378920707607008699846504945423104,4892646137688395506226247963393,3387146613719590219267166638850,3387146614605033934805225116419,3387146614605051960198850876164,3387117599499919468166973690629,3050424501049698372590720652039,3050356800613450093205633241864,3050424501049698372594478748425,2911758290802637286683556647690,2753282622960706511864854680331,3050424500459348512439416787724,3030615042274309120559030014733,3387146614605051960202073674510,300424026853304950734035560866265568015,2654235326722504952678078092051,4833217761362263787724288037652,3723878398533908730527935632149,3723878398533908756916214698774,3723878398533908756920509666071,4674761433972263605541853205272,3723878398533872701730916668187,5031297842006212819711761978140,4952064842608042356492755145501,4258801487528998338446389351198,2990938095398691344568707126047,34401264537855839076643503055573792,32453915531416555043027916178330401,319035409274727554664651217958094246690,40242687682544654353612947718673187,41216391921714895130815393932153636,40891873363218994166107041290752805,319035409274728764623614601508596749094,3723878398533854687332407186215,24016036887874255690620872673104680,3723878398533908730527130325801,2314058351407430648802388578612823298937642,2183405872353313682518170015185293853070123,38944762012252295511121753501864748,329669071140214182609396199533116396333,265865153450103148359149781719745827630,265863855356081473728528659517924709167,265862232723699100337762574941049852720,32453885830527166342785339377586993,27747267378730117796110932292342578,8511596059171674876643642458503700134851887630921296644683428376578984040844157165637485424284467,225985959678008653015776373916385317684,84776373126109209735063856481785886260521790346037,76661109205638589277853000083769385107897795247414541385497344509734394539896551288670062865773712221247696802614,281815159173344405303521543441232433975,32291636424574613711617968346075961,303082807254484881893175529471421453114,2177945402285968904206640183897930548646716,199398154735203475227950520507151291197,199398154735203475227950520508493468478,35375028234414411902907121228452671,27586176753566502289896292148351810,364891908741540593091378091121184084803,10691886244383378458579215884379815318271153956802494206790,30506011840787713996911622384948040,186104252313355968737949532009231717195,4061287241397215290400784694058319191204709305539968423600948837863011005927789389,2482843722555667435134981601133584575632206,133427532623,34888270207340622775844516380742481,307071221468006483743758749000073155411,2436540451517046901664355390295,16876708003264511321536722106848090,41216391921714895419078755432960859,8378060201783972566357544387029934158494125166611042427694338289446369863126372956590710804976476,338973910638282797921386219200703304541,170161143708825469791214274368282301280,329669071140206929202052464347744572258,18824324472458768444223765541557093,329669233399483758415451884722773824358,13630809339458528983141885960885097,249905248999732954981413646400721425258,5620435763430931010193567583939150291674403692,24795162489738342732656,55639722121949175288690,291121621571191647875874471949029282676,41378641286560870788007003403785077,281815159430835933474880638422035305335,199398154735197429860928588432487322489,37930847710032938406781,456863697731438703960111065772980021617776942226507770133725133583479151793023,449626692154106441746137879209937027376947568184905234881259034582984581190529,36835133924360283479665662222242690,16815698448429446380224534760488753492738020233,291120891374731728843041253739219063690,15659525655501925509137795014300558,38483127579149731377223936786086287721021192878920771330589168631707265344383023186200785834821576669607269766037,291121621571191648023484453335724659606,35536663516926800193840960689116055,40891873363220765341770692582216600,76360514107512503009178258496263887143632396971524270430847869406760365170792335080595211625943823651806869197722,291386395440260235077096348,308311653630198815061906333,2776874275948812684198773618759633624568734,34239074626772155843319758445450145,34482394204079429426728637911274402,299849172892720500253856676,369546073332454777291742920949313377191,40891873370475058129221416012977064,75759287197362328774996594911382805533178277554713861005938317192359773985143704977694825039964613376327329256363,571203542491391152730190640187891263476756578035106122997883572183642648813656881085450214131871202677676,308311653630146038504035245,3134950527498510469258329493135143355152328544307800406116431189383672332349346734,34238985495088146722386423364817839,124842764590739396401384747807558028019919089014223798258612189501952931755011946081424307,338973910638286424698845063088227423156,307070978079091239922614695359291003830,35537218121318102842192608975623095,19960139378827648578792758921860026,1022711928559387404959766964114636604079226660238226097281735606842641269068578854128371372990,147921341859509357746309286074198913483868218189223041222759044366622026642364715831836472836796978114,32291804823107943934244923040175043,7224068506856297412,34238985495089327314007140776121285,124842764583324179561710668763538407810520157962446859648797582186683058098681163568124871,35537218121318102842157424604058568,8378056116271824649460059814831551095069256996458443167231236284644541516255488199362502315217865,3971621163802630309371117048780,20771386276807756651026799414481870,3724022261739514582722989003727,36835133924361464179372770690438096,2504637082432525656116913580300826929664978,168832401381554651715684046042964956115,40891873363220617767842298336121813,435152680999441917318191506083851038895288820101700164376326836581995439985623,24016036887874255834744861137048537,167497332467755364138630339294851765211,41216391921714747845126165756548060,2177964679743216948405753035524182314062813,1611696933888469919870675388316972138894302,413441664267445130676271946394722056172800697976892558618928539580511728178144,270821817014423915722347489,34076706411218009645000869032334306,303084186705935610504063659309661426659,34238985495089327422093531833013220,40891873363220765539929082092590053,264537061606031335744268153004509729768,24989077518643758166356126262236137,199398154259819992294605306656153015274,1520705618576899636024408867811401691915327575013594092,148883677931164104082611294525760213997,41216391921714895509150751201825774,460482200520104835067097659054501518738191629247309037759958183083726437094384,30587537657491591993929741843403772,37191879002803437999102,10691425298459066549864707012766559699945812717585494119423]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2416105071697306047043844676559675733722492141559745903650856538247736901584750201743093358486971711232196655089714296985951902043267452899129899147964887694902642938823201163082360339296037135511589291498840021535892016234935051694015763306869027459593146729354953734411180570650247298230131469557608157638959294132386035824828904618582835508450033009965752499965323392130572228221259005952701250419647979409663633441380977961635783000426839821817780966232000447159160444535031030336280763891722632755099744933856193711463204156741469336396090787020002139682512576718017597947797447647636529362813524144937920584635960900400219176237273105588849495506130880641132822065478484809457066660053479851955711821018729717585803772908383750927246119556877297545706804198062909409304486121092687545148547993734118262055259818944725328141766561288356207234725400343435059420496355287379052399309673893958510913371025171436896876356232471763402165265334073196192755053307999812303908778897691930913430543504224698681584489300381559273673011296614251875218653586368171980112291042339279770022461730935495782835488459568505352188080162076027320589886931000659664945174601507917988139438398914779091757360679750337970837011870513420982389483585971428427895340304705692856147371813675658004265377939790152828715790210256674503038767337585687597704599547597076053550339778589328044801464610003811238052025081346561957351107835963208019526055357501850478969133392576238971568929902872083517850886236844972753085243556077494029271616757018507693479125815425971788823985240469099347843576124001750123513676494919210919925683558411342185851449233790321626873204187415315676716903686457988741900868507007126889724332082677950150163235499845358333372254809212691574194725217179018461811647752215551730435913334190012166581464358862121793454935884735584724798251613165029161646719996392195171686126240749615320631597639706229274132021738173413030744860738583973626630465296055529051398492572267559295016124788532506387609428694766673547527586959538582761169655602232081256080965222408566783246755611887576922468021864855865688257321066572050646769410283692121426925863569051860764564214751361013110075868730876558117908103485428236943224881540880131188344196403133025373654062097987958452834708884162318477613766953935984153579699417750270992901594697577170982035474341522612197420132692496293892314194588257537112255843804946850191093835026561772417423039000569151395936081442353996099523701677874084778229263437886126002769876158283908162337212427182946713029930506407429227303384621549132394042716316641803789686359229026447309309983130195524751886629563438924732878298649406051054601379107722461463263147689992654886755534609949524257172884812991311081004735345139839960879177692224228944821922058039730881237361915018252277436606311223180188932522127905796608983978897538728470030712332839145536075747733853177021783792671181497157863834954607629228952432690149025438555446009420000372341257308564065280202172382766124793674103386034752625293615175271549208071612600256911906170700258437318780288349413777776125645714633294659937555885222253226693935137882102157518925946954754366515749929874221196812352990859806803085330806407809142274267756120740285546827271366584833704221376154978249480363900264370696613185759713745415859447322768326019914477298402941975527032364718479915550866398928238917258003688504215322250956817294644777977133357699783310822963775727011980554656682559230361973803495376078064327294961772557676785516468050775917333803801177781661570491063051805338193140445923401488599639191886915661562926153336527076441631589785316621684838332253868462231207064844976200260641639324670151113616642721752444776332569851841299819082624801544990368951567155968946104999175241414065181491852823756758737238047721852035979900484952154310229403077491281547700469536726720707759178901340035963271286823641148163668533425320653240438063618319408327114534035479122713076161152968923407939170792065317521172493027276124543275891882309155323503638108765291592073954131327941719054492308027441526916405799293452430856162148828395647525513000150604160782982019593864073738100322455039257604007840336705751534720498606243987439267229597646925186463972684252103288667271575239665280494652255489369666435900084416737267645260716097735508553413823632112359850430463685089472321323982045268161498187000)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [30587577290922746492262432213406724,307093723763662277548086277,354244615838900884223001227105633670151,217629080951426410447901704,167500901706355972364752476481194300425,65541439289996278007062586187894935593758103604337778660664898293698037407403191689453841250013745068248121480203,39025891684520515013292452289844238,346269247864191388985578384743951602704,34076706411219190308679180481565716,10397706959259821905587907771238521048732123307904255398933,40242836246230734011422724123431959,186104251986539797038605711113086735389,35537307324328882912408855878767646,4009416005026275777249264019020777722583774862504728864675486153207409859904410662,196741565438495168950199081530099504167,186104251986539797038821883895200617512,36601366995458328400946,6484280243507652239745743338414843518619614329721940898393649370895418,167496683272188095479549585862881055806,24989077542822864908519854834488383,319035247015451934377179498607323124801,199400832379793295355993326545542648898,329669314529122173022097551713954698309,40891873363220765053507331081671752,33512928344877845629743970701804012758477181931535371345032517718715216757340349404234,265862476033328148629048984453708780620,4009416005247266497926502631706628088158994231131716316375678863806926465150751822,4061287241397215290400784694034373948378679792128119251301725256868968207143670869,124842764650024946090890620117568215467765296614667628616254345719044886965854463630775382,217629079582164985074947161,68633069173014303263601003618549220626385279607314871342948811411262972522773933878003472428259873883,34076706411218009645000873595737181,319035247015451933934385583244255958110,272041222134033838970246244,2613536744848745601196870644443395435566186,2613538739664552457673451572660011984229486,319035490404372015081094682800634729583,30830530399284353119650688324736116,319035490404374432932769940856003105910,2613538075050297037416617171682890379990139,4549820300882783025811615125787954563738866815,329669071140206928759258548984677405824,1377623212093587274734823878118701688951938,4179574539400897930092743857286,1393962083753669612098404428772832206132363,329669071140206931710809658372243592332,281815159173344405303521543444453659789,35374939030194263183035345489990808,65541439289996278007062586187894935593758103550412948210089888489116188997580473662728628251509576697903541916826,337644682622688424010962953846663058587,337644682622688424011053025839210468508,353595011656118440685056017081438377120,319035409552038212575270650831606650019,26612502210451127562158214848222373,329669314529118549048597859022709200038,1393956766030548562753812837915250739647656,1377623212093557549660720535459587714192553,265862476152228425857607645679952598188,11240909647793338245559957897831933917141210285,329669314529129430118718006656287380654,319035409274728763590578918982352377009,319035490404374433523083748017005663412,38944752108731390824156412240729269,112549274669588176191760116055512861683741614478521,281815159004974888111430989679873496250,4991682551232749009157282829499,329668097535028354859142040314178966718,1312257089681684977492102234069358424364228,281815159004974887520666802760361186505,3248595259542446341710177146060,319035490404374433523065733618496181453,1377623209902938420652772611649848906093777,4090933635849346378827457992466894009712476931709339821759264292348980703170925779,6154876281482291610777537947851024582776945037676667802837,1022712426975604820747715270247823595775359818858476529346780974801389291723082150245407659223,291120890849837898482719613321364575449,976597340725445230554641515441685107775860971135289703493548181043926449406226338939358239325270724580571,36672854840491326993900825301062876,13631284714478243793343585982878946,34059274318991254476865879747752310580186956886554839507074425362205997369108225070308,68633069173014303263601003618549314987848940006008135690483211048804704245569715244622084532750259429,289792069037106485731966518923478308076,3387273555357886358414428935422,6155223513081777924441629398720249457316143907676126450943,319035409512424132498784145951800956160,5387822153402547616185897653508,13381427246661046599890727343909485176045311237,34401264526974473574284728154100998,2177966009133472012568690941952080027849991,2177945404801146180400909287307710673982729,265865153628345960063431576791345009932,69180182227382505195584711499015163318862932299215865176988141852938356536453575327736709009547728145,16876708003264511321536723452794132,265863855375867962913309200399693518101,6807799603513459917281747519459079086703260062792427768166892693886234,359575808599543982916462821182706619678,33270094733349629495879037963451072895146881076653853904876041167497853721689698342176,38944762012252738395109109116441890,5422347146567456035,3387146614605033941402294883621,319035409274728763442968937595657000230,319035409274728763442896880001619072295,460617562613519507898078506,265863855316467392913848112689118090539,319035490404372015081022607610384225581,4642603440866570072672636911513067123387618914260721665903186201570888666189564090819573686144894719857530158,30506011840787713942824443169248559,281815159173344406336665323354186847536,186104251986539797038443574929431729461,319035409433195970132075746549423936824,319035490404372015081094592636654720313,1197407569992621785689112292567490223501408153194992955,2177945402285968913879522750578829927388477,329669233518336882371614941388966729022,30505982130226771093715440998552895,30505982130226771093715440998061376,8378056122241039219466540834350047232725636169445558967870206238758479388981851646460800239408450,186104251986542214890082795387124684103,3050435390384248141810139534664,24989127060424436323730850799293769,1039013190695423196285777897621578143927730543795804112766707072011546974468114196312722249034,69726994941181777095029592910595370095671671204455902634163957171547231552393996851266200465062761804,43243602716466869210217939583898957,284473939723092858836524129850534270287,291121621571191648023484479724003726672,338973910638282798364108107757937169747,4199315081582879372452476130644,343611360027678467343618696126251767126,14553179954281423016602930609980005912969681507337913704128301905776791975775792511599167752639839,30505982130228837183121280275846496,319035490642062547843209503895595259235,181247613132942775188839916603676337493441341592933,41216362200273177273371357299479912,816266682991838818778332534402065935880997815339758458670002771307,4318229862674610502622675375468,38944762012252443229196128323900781,265862476152207871757274762973417051502,40891873370475058345429382498850160,30830530399283615249887734573471089,329669071140206928759114396404884706677,5031294213900534324130001360246,265862476172014912385840847372339910007,40242806535669791108290323269817723,30506011840789780320482652052034941,34401264537855543892709526683784574,186104252313355968738111676993543247231,40242826342710419710403518674769280,233350872945350490990253442,112548115542683681642080386032633583068787452941702,2177945402286038239729172541724987471959431,124842764650024946090890620117568215467765296614683962169866550765291128947011188504925576,1508710343888484468927400605770832959914422920896255370,6888679443514911836665748564720137978724171496060049485610203524633995,6791441433288086924,5729401736827434325495066915978293859757774285890804868922748283917709,51462804631589371384680780735146379732276599470188861316116385827289306513,2060145019191591904061881324947,4159765080920656583240406111636,2060145019929749903983484867989,2297891170954439494140212549014,1663917155695621200561049802135,1339513580434639072724848902932259241923992,44837128138666010603156238685028975448495149591709555927790442855663146393,4991675295168948024369145943450,4258801487971846296999347590555,23853123972658047252902510973785500,22554891247294107817265478655645085,23690844888787910139488159622337952,26449272401930184010181749831210401,4258822046794509613990517609890,18824324433768419273541642602255779,41378641290187205524993124046149028,3723874771756197643273661879717,3971612704273696372927163045286,3050424501787514074752730404263,4991680133381362016662438188457,32454242386275208689749951162652074,38944613459448024149449728915936683,5031294214638314015085836277164,282477826099539874121385304745142916525,266529037142586083472810039644892960174,32454083905771664273469045863880111,5467047890685610293948526237104,5159816296010221388152397010353,5278658539781617894542712935858,5120204632899912386988392814003,5278660957928441062175480714676,5516529224629542598112285496757,5427433809428478125151754261942,5556140887739887628072771786168,5397684562711358952885683885497,5506661971942742462745298212282,1393956762541558138892681223561215836951995,5348205646914213787558210311612,37484279964356112486494038563165629,5476883707463961467058070394302,5397655544949697129464526443967,5110298694438806177156432041408,5239044458524485725745940960705,20446451717255293473953898838627778,15239595286955492724778411597602298342275279420677628233199218097692949363049378616771,2052684268412308591196439956953730719520196,2052697564506023028860735139029302324073926,338973829449213588103717753539706951111,40891804032532165248837301326058952,30506011840789780032221489575269833,24989077542823602778282805631817163,291121134763650600325988900527522125260,24989077518644348462157684579407309,40242826342711010006213877380421070,40242806535669791162333526314456527,319035409274733599146247396112355825104,1039013190816854843340288386041232537879337262169910451790242862362955970074746454768810989009,265862395022590011103406040496258684370,281815159173355286373893949836869506516,127329988116191429933616240701770671491937763887633409383503606643983208293290256510752213,329669314529127012709908758941419443670,2700646372811450592630153928193565184267735,184168743150449764029975468500600982836608086250968,922001469096855259593302313218604280998436431915783642,4697647409564176193508781345950378148261257127095256403939614616839671046895025329750148065514091329234671068,9321349579473088202872748373890716866851816435138049157880319405389382784379752076498947861293592216693380574,65538338114780042978016870651187933164860858217128186266464374276509283437318360105626686975361124494233202857439,522114313531029691444140985294767984757996711282538809463375073649818014531048761310889896854633175532330651656656354,6699959816844857358103079459111000564008711485102265478242478252889571,6861719496847761196871081549633118348050534351637508913129099914384868,6160760883501844562209739157370607950535968596651454028620406047905253,5918121363497488804057736021587431274473234296848588876290473555662310,24826798475877689269710310049158631,27422946905149826026989548906583528,2654235326575021078678824130025,38944692687610538143571344817657322,38944732301691795347797735627560427,40242806535670676552005861328295404,2744202514559910711518225340364902214178285,2285679208212024933180576138838105739641305327725238343696461104898052233791186992546779239918,1520698310934886722276724148550368777266318410611955183,8807605889491312172048713624598073716625472885207870161411042894219720306367274386092213460686028349557446128,460771810079832627041093502857336901650322994166656150652374324721,24016007217213620471101816301688307,4605885060914631650297805682447693400815100702951129791717077131003000748559947893307818628662810336565925374,2613538737392645261733671389052576612750847]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 566142438992583565823722512157587318060317747174804730760502242792181588341866303011181694896210779635746993933916101639132402406622363993510737081523184099602601109533573256551774225288411429193607773065390062357365996224586745226048777726252294309547251685710344346019773796766603935261008576411954686850097769285971669867360712773480404262429668017732610161687581819160754190837423756897456112876472253742298435381401039051081578931510537271486573656878870336056322040458703187917707383744644449370939784386829458901373853174183143408628860038322029251366661517226065185988906040122536576900850158998291854428175613510300570715879476439043532138563183297530475014999620083373891630866166120782881371112861412348958498617491622731178346931723500650999555135353098158304019125124164817580507015477380371272401749597662498299930121204932673885296210554986889355268619056857398673764101355681014276472884036742089821027680761411249594739057892631276972101563869037148566601402959968061253045236055083053249568796223918258163679222643178763460129114148519736375443588630039565493499701935861936409226037540512502273744352892789332734802795700471002577244521987046182188538656245812574374301968014984326313153278890114991656974512293136021869115782676107463066673599140361257457885852511336109170826966678521140157821749929607934468145281355115633338134579363054664745116077288981288101674327269950513588299559055229464564079526017180261524538715450342776305946248671436947425068712569140645390388638468581785752439072465577935145310393730468459324130044468378490802545399523535257823572567344016595894719217257768419377372504849448088143062031368737738794108335026258087605357386812363375571262655276329889569652278004950107761576849682614970823085901929556838670540832199484295939982854021387496437775850043966318145479066132863256884750548740989383766440889538099237330050039704696423970193828817165101988999096664578728096970643324933584239787735760229628599793456570255599499926398270587113871673632495290942339870016635960476383424750245013749168600681682329850293561534741687561107353748586248920030998405526732755971796040712570210718186123492926475541460874113329599202821000267338661250456166015926920057578758757193951700692316592323936142903841276846413366199359922222277101221947774966477426480261994340520968312492989850478625206179389466424231908019249317858331015799169665902312242136970645715419992289667757837682743604834507894658111167499472891353708311394130906278894786885284781878069935631397878173886632191851366582042609037935330553380892333097958810453166194941932065545650060771381767154237661121107824453091923589601913949979284044460559430779117773165779621073363205605352212068972409736250725391821630079378076557509886775392798949760335880577859027558560693650035146433288645436631624788942080512945878452142495527965259012799735144114218226591524535175046005597851442586539530096522616456370087516515315601725308749041821942114556898570441860568087700516145880495764693585667283745221439969985884948166508692108694675772893672106597972240994049946419361930978115971337038032558364397809200666797753955522527823134416996872946139002249030892826589098355262154351214976203377740801617548341594886439646762549563233104763402538357628034724035539546754722010715023042140113212842970189658077631810168320068870802675162783919724616738424044503156766559586271180172589415647780926844464999273576964400098815330921281360737655974761080395682709326780462985648061547956870199793508521108180901791317542775289365866861297073432870394557149898034340231857493813533754727853230058169694822494886029532919362509067776722243612274194451856622036142782639505227566501143194949757565833852566399656235111059040643670862069413411183717854833580626933122851012397853919250686076010422734379273126812997179780100026100347793721066205851193780079269744095399461411478547709281050802208974961194967395204536267345695404851335636655892861486070429201184385887609372140409062406328352820277683261351692591149624965751390421760653404382550991366493093835832657739115089748992989932)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [319035490404370806155329021205692814848,96424620197617562911006862624081895204580791368560647955158532,1524593286639964308753499125677052647446021,12489468204157183795475098122305209310896199174,40891873363221060687834253123819015,23853123972658047252902515537188360,45600675622578395649548,299846662153940434245686797,30505982130228837129034101865354766,281815159173355286816489700222483830287,338973829449217214881176597427231069712,338973910638273124153519959942916675089,303082807343625028236126541080311371282,30505982130226771129770626296583699,9101175951535670448962948634903262666481444479527556876336440705509309172741088496096004323595160601057826324,45110337235604518355628173731927573,249910522426229902497010236862789359127,338973829449217214438598854844130203160,265865153390682024259572017104729675289,329669314667782341886993766230840055323,329669314529125799651982443004286211612,32453885800301659398955601280636446,265862476152228424824644020745326302752,319034922496905530538442114549614122530,281816538377208335130078524237524768292,35375028240459041000980267101984293,319034922496905529357724393042636445223,36835223056044292726752563427382824,2177964679743216948405753035524183924676137,2384862342304061605556184022110804228380202,3010983891037698274403704862644946802382379,33512913523490423253267665475603289235071417593277670901132197612771338094561024546349,186107578935593293485531795933704230447,24016680692862766306410236666451505,38944732301690909904082197569082931,38483127579149731377236159001944294637538803553051227599555477442069260961886840028896912122620156689844370150964,1524593286639974212273813408719248619116085,329669314667782341887047811617607128635,1026790974837260655200121788702527141107878919491084031010152554526779342693869590671346112061,40242836246231619887547615263856191,319034273459790960130052846059988719168,2177954044864535649456533536978813642348097,348265037206904216298512341443081999939,319035409274728763442752692241749251652,27586503679749123269300707125237317,1524593286639974214691665047944108922082886,1269244030291959327686967436775906578484686077534148170,356903639985527626072656766729055213132,225985959915699185630443360807448385101,4583730715158440493316091018393323496067321725705613345918658782860881,39593719915587217542358865932457554,281815159173355286669041855016759203411,1484780446785067220994414897568717773987419507168155237,319035490681676628362598036925857142374,319035247173919140771102373584718272104,24989127060425174265551393219450474,43812263020971992112173861098853995,5909916472951410729325791912347377281189390835101465056876,37930847710032937621102,35374939074924961284736969582941808,372869224510927031456471472890807588466,168832401401367738744595938026693498484,69726994933030648825269904603072458900753769265485535832021807375388532597716375575732847696864089717,329669314667782341296265579513528194678,24989166674506431271601809581020791,36835302284206806991090156971333240,329669314529122173022133580511510533753,329669314529127012709926773347981989499,149835219618491928715683951643885867384641567680682558931474305990399487995423437712059389709528864381,149212514060260879009065218226780578376739441649253521167826593576863378912169733581280902,16226957768730665740421124818310793,6032519109376570385808932180592457174460436274710076200605,1393958760278071587540804192416955302024864,170161792894512194073850083318678820514,1383067729964322290150238304213987380172452,27719462521635375296414153841480162697434784365853714442572068658987767476,2223426150789818021915506885872847412121591735046059088139472125698715751685396149,22123727749190213382068843521576820494615123645,11240887863074984912197657628619219585390286528,5909976340443917542420293184788708812340355308349266073286,396611798474068548826823273332055851060287046895564484419233781457,2504635087292190342452736448408576963516114,15239595310477969558218943844318515243932528640051756278664900901465606601434880022234,377181059268800736508475604873395809294997236631279324,338973910638282798364162150953465616094,721432658745595373882514107473481866797364054684341991,1312283015469719225233633572856952639461126,22123727757166311513620549904851856365577508615,227087666183004265304402902469148264379881803007390832483824648224786371581704,48414526210852510768006950322363239986562634938611831073937164,227087666102104671011994493031486557369067359116928859442080999853249257805584,249915309540382373162649961903466256145,396611798694783839556142112187066295697805249262219105654372308755,21410087558648823516468233765122735328199120661,12162782652464525098314664879421233575743419268890211260182,54886070819593071477580426929527960237316391870148621669729240348656932633,53119223754814687147997129428785041721488907973273002711607634147364312861,1436887037817457748089497014821253850370454123369731870,181237443916895035462965263866134124828507939215138,1022712426975619647563554693950133676534322186396092993014013639384912077822811760783629227821,37930847710032400750385,249905005630645305594903428385948309306,751327671079381300143742187551607743700505094623696699,42724534975367907720706514253995294126231641334094986362262034604944589366102275331936484040884910158635968326153644204889922,2700651024622568841395251049110788097120068,11770763109538004475428670007440092314862506571931815778118,329679131215370339987644606066164504391,138255371325052250088146331120909686602,30506011843208074879754457489086284,462291451914437900418791933892018290201884164591229861376819616279562600060750,37045439875956803999568,218037433347069782943973706039581472672395006874802672121830367767680971282257,751327671079381300143742187551609514912241527158019922,22123651519957847875628673539332197782985381715,11770763109538093678408134901956680582491259438317898831770,59179767377545468843932,96426042353473640226272527959391495109624083894238692582102941,1786187080529883188087479738195349457155336788819517386009637618574128079253378986,218037433347069782943973706039581338808029465760258581886512854870055266129842,562241828791627243860242443022062809239555899435812893070514624919556814081635543016689667130704607156175,127329988116215858582191957562510208831954996216887205971944633778905355541640947419322334,2783027041501647588781717526496,303473439558738934466877410,463011605015020469394725801248019059299394034906894088384730656427411121251912084621928909245589607511482292591138805,1915045585622216253755961214211578569183456013640586468706922990837986996653445904205244536822,1030865046790085270034764211190968298420183683928945676644043215301107155061965442458388535291,12388433622098724401749473266470599199566570544199016510884821459307008879011221973603772958553263546815620524972133385636428743537993033862779246591]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2525245647425103462068761966914985774093436325820086898793804277118667690078074547601215084084190247321162386317584529665604869192209691393888330856770232799712726314390239028932037318663811053781636127885193266442445403058631758198044469578897630215867099056327153768234645439587218330772004851950952955074796937120827211839620841130449764388309695654537823418978249782878595192076411145607943341886134126792356044053498629043300409439692503728246357341982177202707029963189327382598254201068692657805963229597451832261433054074088586689669420538707046800468341828195434308184510992611514721781034700644129901025979736918408322534943546666649502504074957527337578859510108075623900645350493675540369641961372862253199937292117706374132819422937866952223486574372624411002131577567517559123004861160611183018904840407101145110038280309685684952354314651045085060926024157534241745758015620439665435701254266453964539435501423293810154183729833580755355931237965684689162740651625475745858844428154638966259818072433118606743211709488436949079659846193626949348573043022610168660061582041420842338960640913330919894619588327728209501936101655820671249407729083415162887596787939235847906558223765451949100751022082645402360760821797675233047121935443178512428038372009904111816325361003130477537557643542291275965828717301894714861027483078270548500282200298873613570103686141037043072282706851577635390814194516243425889585131128678775803281488273501921409139789172571333995723820820979423183308219985715557114217125459223361022464742959029661396855463809137101630887950542702269850126089190878526635597305280344741301006254551822619953594854719420175261193568008879330634640681784596241458687261278530428383446643567012935119090371325306246762361331375002846759877763392558347737182857080180777645680801916504505643084302674066747909448624319537338293333680654577087100140331148321123142476536378903433447470856256209112420086866042920530465801068633329305880559971478554739054872709854384819627623799092297706991306669411849838480042249433155623078375201674220963352231725406444170411167889345194945579697012785667059981459336711896313819544916645950954053529876927813249685407566512829888382266617179703891337742073912488134535535937675490509524343367516894167023013534360059377352816796910317458741222266785836325425044742896934539259910345529742898454471311646170681675455119082192565600291821865013406950025780159761236009966318592892319421037166692393524684845535353777249476625498323445198229552388667232233026579495930567809272295137163389154048877071743239731292467018200593826560352431679828100677823252592383923020248398259462379375601175008282273443856462767107241253837502930074552454830589622380433788211050312853249040437652290035232453744248398438570315102120810870231345022442205815702241054656570847064180918535090945595431599782276560620351995626195918735013571399684287400767197591722544949069807689079499854386421777501671259025299127382616560326235754153439867443198956337068194778237123024367963190852166252985865281983181269151828252215019666398916925753711192530247461719317950217895970343699545262889830665939050439888157213281542862145939853146130100956767416674879950451539858335654771081814614664668071221193354403189928123005550992051853708907347526971239080702331843636192247403898121488517)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [181247613132942776000294778835436436262415689062418,1043087262647840194016184230348933012015245751638270441786798219059373874219362788617493158088,33512928344877845602770859998194803315472927091055281867355511409249575637329950283982,1005820050748408631878374614772009533527290992633583826,124842764716729332337580135496453370555584122116804036153840551944449961829656682987788607,1372182016887044925947309922495178231978313,24989077512599129068282976093247867,87584989722538481366932112056698429869931892022153883202886014,1111044635608524335937716325100062967801693405871156912033164599182204346949490823010985565551267859143046,8378060201783972588588718465334481719769854490070995275155435607624802553193155642952131386284424,37731410423490511291907692400571844715080269477481735935752610329580151492559933035444757677850902343359825811897,319035247015450725451359883978148420026,274551568421541406780880607574846573886620546700707561967771279220626322440885215439624637,168831510064827929145842438896233224639,14936053301495453708706457387360428818326701224634590415611824132731928655592589367750,50624581027007472959886842249680989676094289540593778602285525,93547390294870793949479441731888302373175064926680,291121621264182518133100163774046476761,41216362200273177273371357299251676,844452400836765209645435170059671241065659385794195296059444550371772225938359956989200158502931866851816,187008776485365826991978976731305186622673533333508432024621860152366673063547318227704306,1372178693655014117477214264705975597079032,89686625474296026027937916274750010352062072975064398172950066845743531529359251096398894912673782271]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 176689169233699488340845988709322240589659326583083557156130351380350327787239287972351083619227305173494517180921285799946461758576683596922856620349746205494534002407948960676940303395781076317127070448123153412197218069451638984274234766583269855725432620624416432849554232492468472585141760186813527440542941460960185394035436216290309495296494244648790915078907044713000847211042473498974764090146770708015631112004726003450639559566885241858365360431524543182056972199830386271521005570183191626450641422315639450714572396283204507355388209806587533247942540823791293437883368828607275814873711194998332348570871219617825509545021701828552654465504751585914362513858342482612665580898948941155529295673895545120173198443234741841114312722037729751587966445792122796664021681142131418324662374985139678751409802166723511222921372808390723399574171851542806294443805332433197334194876990546668319437402522449411484424364404326571087105453109770645807700415979469264945827525915728700656339113848989362734915568685881459434818048541016473216138797349155246151922310813713226763280676259883855165070832068046970981191175280373443621714176485981425843629502754013380205516254934929435432591141846625202311393424644897494534156946527122377462809252232099643421703311879783975296234776895138732434164883367686787991353551559227412027181318346926179990980049576637450862188764337388022526470267792299028926090940567461101225144102037459613993404737444883764704565240307007209403677428983478095996492348419932401166958407150294411868433685579140182613509337012100279629167827248570849600735765602085220097006492430594362941624625887714946771824057277917125490272111889004024570238852300964262574574500784904236526237956561848424076703738286318363563682270269721151044438756961807717526981527694104901494685036421560290874507290324650396187491479035821215279665912484524160815061036815507189132125475092047874569574477149130673189608875621239744700238047654250809524076807129061228156924434166421028717943431757412581882897497175256338289443426979014059570933782883999523581635310291441920923096957971244855807225370789571342613443335220157989445136202356279596324992604744588644277010182703854149197609613027236703493898605524385588313102619529793142954271733633214990335409633358880561093913450789075607014044792567736011951201404120324534328212835253894209584501765305404843418257341545328113418471536922094820739564811046475597602344946065210343135917443453167541891136003032251855359161798013624767194740602048384122681018802270705342914786126256677191667819073523071520854943631591099028999630916105011006140693656091064147030308433267214933446342966606430802406629797519932279118732704246665270950590525620049762599809391838624113279463039672444239501291570471780012240903058457495261761927969451362222291413314143175995022744064865942003104882061)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [103082234566865803275500986453680715675509943472082779726143385979005919795834722449790772891508382272,1633469684808157361949505861260407424293458,34888270207342689117425546511817299,1312283015550848863655619528704559545850453,149554783013232763568449219543748156063,3793083421093965442310137302300487757634919759088708247025872643133457120233556492177609882432547016034564459948356508352,102681240206834404208872929100778598732154133748421,120219259854805239227317147093373994968025324264136,181247613132942776000294778835436436262415689063183,2931641506007522030163795942160,338973829419506653938327470831531137819,4605885061461244054187950732491680263071321957700407218719801065622577086494132450615815146222005387205384996,281815159430835933474880638420690148136,22123651519956306293636000206523788764974095149,274537909016069746845084800677707115891236372700415013992677504430218512604679291246484270,13634606934320586130615689331347668588412543558502762617647,96422560478707462271152712839134778468715910233709273130572595,99641929076151468717825818643073461408021306004813782291520315,1043089252548136657812735612877552620751992541574200360891909932800486792428108961632911629116,816266688042944117086637481122438683459364364718188909860173060928,20446788380120857423046718361213763,37322139552742917549580387076152132,60186612013932041238538319379773851036345091559689182198382690897460992839,2052716168505033313294209350565311702735693,6228792296050676321308067546083981567172968444049034451792,169496529393985301621022877272946449234,1312278361711400486564420359292894475590486,227087666102104671011994493031486557369065365274935182068271644142658837289842,766335836255271964897766767335262818251492733767555958,11285489353472046257530441827488306965240617848,131243588457836328208583556840450926571971945802455681887323734543054578115985134976862438107159993211,5909997299839879846613365721810971086833696123495664589699,1682412520169760777466297363884065855478746,1392043343244583934350798068552925136160306529123647818184446834568711295994473970628300552068286068201586305562072605950867750886394,4852327574717497201906389099044239077547964556294902083879029509023161259444006349027184973905267624704275593462253362175]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 24183251740006751609165472696850449943377964623724072518238209275266540453563470604949336611180967549130560621962418883624506928536630883706135259986920180247920523100391662596166044453938042419915780423138790460447853763016096623758776251651957132186712883437673763662139515086275332616173581890844807290110660923469739138802736848360880346614773410281591027817613016648237826439971798444362936154198524709346622185377639451211047615178772894792033705390218599191675662383782976789060081370430722978465111142865314918519826060886780950365726027460360697696464461313057689235245015609517094299292599590457134841573746279245502854780457766505128938185904839984885341462656255412098174432749661028072870975119531023310268517800749795897990859881975320304357540979764358447607336056648121887224587864959603029451443626461067901527563091176573572537981221261006425147487845660883745615291203666352512509276648537521909318837293975318669028046877565410035625329403036630604874905755541401005259924038175762085252643615633466274394128815643254608044356590662591666111947163596864706222247208242871734228662648347769351528037575944569857851447732908319352844426241616399226398713447653672067587040469558419377923830214181831198790731005613764402054340434929802776962145943837118330462998833637846746212541943335503231178380843389548558174442475650421655893368873666888436981591297113344818692531573901127797510812049658098042849199036738649678728222338057716012514191481383704817317461566459661892904930925999199530471835052765166237950714354879329805521690122879915243067477328226661107319703395535658065605519576327019938365710941742337908966347079868934974748054734584308494677811052450601198973257471570674681291020728809253543359336225710912035971840705348289263958562563864725574656404527779367186123775794951743583567444666580572724807293144535582247630201465890592775000446568965509450643326928682851528749595513625079861485946440026768299806684234711401010620831927903441331055117900452181172947752577073584562485966789250678109292405012142041807949746066412369787102514973094566132712024380621086361948506354052498127206793154485166648945759632432443471501153203475366899682345566469569697735996381829787382319158698451737189444468171880898680395215199797867409617184506587721193035191769957318862599000583622661417859891169076029386274103585089541956347135508966776194439750068688279458880216365880215833891383030163325460412666366874889340097403488437158093650063808817578926207328232371568092569682205866645810112454100322251763335707607384883059510913838098842452546195823292859540130574520205200395506288748941092901619605308237403520881838517768194788023930383010839339478047165215611083760810910007155038221886472045697938493623148611150623781688699778211988246285783826260232349528649787671146010192317469947643596497498542299176365298500470861591156915044526170083941328204132215968581368262862156874795929)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [16054320654105737878313590658392539053479957589496244821281558378396179527544395162668426701839371,449626692154106441544976426442642576469710810175673424158069582629156606712947,20743062246510146905003958746790148926047556835682078650236669351771713556774820479531361107218146814644784613984891935235361,696981374021574484518262312636021608324389,111694650966096203702588197152141438696898802048342889495338282,175756991248212582394792564435435653304616616631599,1377612576241350309968570262639185996029233,314022468287957680689703389702132471864164965802057469516480652246431871797268685054635875678708808006612743107386777,314022468287957679869417614230109377623643668239783616894476236557822375930154044932583725576063318846746414186765727,3683341862126480428804912706283715201469236066040265083136784019174441415980096961,169927165923411123445792430053704900002181585597907588302738795329713877309970774325381725393143005150316103296784983609084845542,16554922240315855500395562275796139244085508474273672769788547484192157212812245742401840738737653,9927373054640571264766999930674706920489191965221236983908677662086766623154438706730206555806841406147272184,1111048470206694666464987372800795221847750420448075040025272438561245518489256544446863877953770490306047]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 10460188545828755851983682161548180761597734991860834412300841698881916936097328103866049706596446758784643278431352119943971080021681530759486232760352865624520090403404964024281046275942134879918461391658360925991238655182793238472207974240745754785675513858682884412999104749501977096601118541290391598496789735605210937197541467839651079783433807067829770633177034232096056309545712348220896441770425771347011351409805311811040269735017309525941147913463361473654230183973735160644788227693674438566824401419047968188859990847637279637384523231430542155012652874282003101210675058487980793217394216176437580364473691287059152624483422284152394901322066403939822421047505072560635642870748697289134322666393624955081449039371569718609366996674182670332887050158250540009664203707297232867871779199972553133846496153935413984753618289210941679073647682030303173526094065086683425633369527167081223190772058299975279133302823179278304393346896987980003656428632759229332920564788935160704181193785548586229068767887033887682141148294072367858559910791218517110608506935609516671801286305702309979367302343940016580158750338264940767998539686050156201503576770254622794246239532058200019451968920574557643957170859442141057776696100898708042202059563208425351329485348871709757066418087119924701334915092827531558571313938100284104228601573135440897833127268843565740333966210622104989582196725307802116969252085000530318124382096298926062772731928144367077413960098826279160864576501237418589768065494454944652749042055338228048546392061314246753847218102794965788685962957007189397626301963596442487765449339521045290716174532811012075640381851849177284781647012468665268875632116944091627239699178148804363207307931612490030993782430683989122943890959201273909803141002565827756799590917487512722870080022098095799243432254980815168834610175809322593045754319387121104486149068757560793455800071741261438597656226503920241191358054577206298719147735699558380938008557937698255073014115330770182068061771765288361258579803336926520952001475597667069972526714550009853838019796087390567854972633490483773709788503549282401294604729530998387000503056896007996353724439954003271036597620835720619076052963581502832870738123509223547483848447869769362784585460682765956842554745265549981797385912127432355535862518311339963059974492061152179561640309264740530585961685756112339621089142775165096216269240362574136263310749085417915537788966819578786029272083785139180283958395976701839464811424849276846686391293727327933322039322069223515036033289484496776033246847612867054843245222531538103694196512407122495890937418748140591331905308185437823211042234748045294866631855870535680485678468067612020255265990111860139192456430993832524443398582218815687733346585113789979393594742773751781435679753243253168256)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1484780453296873923282177064293360642673234124901195294,33512928344877845629743970701804021747077626925921044027245160132034858396239471844941,150928844997184697117351696616239071129010197332369725872886125318998327174140058881815835421885079118,1633830183008374050713054042129965587802109170118735101047603048260643052562040626729345097299,199398154735254251145392007460687060714,83086567492511345271116615760311263027,1312283015469719225241012865023169052811084,329669233399483758415199645743065767765,80356661767205337177473120537051608978465779068104641432002427,1393945464103593967107761829447005251837826,16226957768730665866535124361912197,1142339545505609103959407368344410893520582245742755061170569485599681899660446354192031854861543105109922,15239595310477969558218945451771501956474262894446986043595825372804632264445673349048,329669314667782341148637583726712725435,449626692154106441544682181312485619301525660336386951913240021801960292753342,338973829419506653938327470829652090815,38782482925963864054634773283184576,4842033775795345597371700867283009405856242414529862348387989692754340665014103722536991568706757540588365327463218683843,4679299418448771248602914386835044210106727471345278832600428996734177396380459383315348347326465789508722629,1111029326422086701236618247719798093099878666818154955864832926863560873036301007656833238679491644366794,201698645310836109923074713529610472865379345113036,24989127060425174139433011466870734,10750260579672056728760976734316887177308676050,5060991475183430023127602634708,21352307305702519899859334950052423067309511339811283106914890358734651770287409672012027461106341852626585724844658851967935307001110490,307070978079099702552186980240160399324,2024938603241262587183616743929417974534512215573717326838139581368388553150934534485386469342,329669233399487385192874699813278982111,413070058413830575936311936397992833952908886622804076782505205731,70524234130179649871574854335733963859225766797290,163511758098659948851012403922512584683,42269690500955571663360742675095532,218037433347082950998414946386030924370451601434754687172280808367198591623154,4605885061461244054187950732491692928162568313405232363391614674864948406846410764299854570836665692523175923,416361067528446045237179350781897470372871849982171708245178851320,1113284380450842831232100488040391441756842651227658477520074147352494801947223504566959435927709939146747,30587111734788650434619081302286335]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 89361462552473040423921850232917862520599145272653318159787324993525036295108061594111346655512122249693904207454897907441104894332475290408927016752378775121402620600938745099446955365064629660686526439977201218504256384710408245824185143443851758183117351920543224763413861704633891353374675481884041158139174117054646813607140153799969797149641336306200451442223505893593679861516589735300541927548931434202989767325887604638050038570780165654738306110651600798332814114099840893801748372939322636192283649553712327449920086224811088407108468790373820957531289078594458640719870781994418899206104161243291556736050722990971466703712650811965326430008405529701264914429423203532260078262591213039064796433384667464428713922931514196326022994355187407467359629101131574734714114052827281161781412359042607332290936238775573786152872141289232742722755185052729797219002153030339773385092653730899581525917923691110139512969091433293996671958504880627266350626671869459988527325025868706113364186946237916455121715805210992978170963330038534355346260658056128388481570568550175016925066784129251812815707555628749202533553099804155129670897534734069807722702899356061039123822354445678521409614942550132802348418647192267172350462402694532434713973007702569419767955372061299027587003514156424149704050146356951626581101990921639570184931096070780245036002899564517519814252155970695940820040260383496659594946785985331934016304508545609023167882830948309627603509916431575478777572217176199154262548548607285487251003608824985944407579941317821509745694314423820421282802779606233117222274714924300127947710850825074218595456262017243921783419012243763718910891446972582008277650743894997557485870191638306647933657411389865836979039260213513854259896825914235934403783447270169692237239551129069807491636725482026878610029277191823006378531277619462820134935425490730152964971745483178814244888335685033531132822632191487068473615738836292356360074150680153580365225384552292896400731509982831605353877614098977826773001975599259212556257268979445218734046793633481736147437188863930878822010587936220190993833995488261679994258665076628171999901742893735857295083136961674313492159371999188354095542896382737341068775101600406600639243600213941586920533019938279979726078719782313989966012653367056381357321639651726199272207444475867693277890762388110536561450397748696478965078424883715038686660385554321282605752110750653742600480766735210683379831944487120892761547813705090197185171778584742977252861581327952181057535791132212318654109387408021914720677257245247482942235606806897038374957033649028894965202720734637126056797514864689333927615885314066688156015967401578912622162867504904391279729714161205272735564821062805395513785099837015883197448150237536181154120004947976808026229625721681751745486993362809726278273585254560030871630593221908029336504398827353156793047199970153111736585592374212)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3733778287938067680007212081152,24989127060425174139433012809048067,5003700207369532285231459657859923319456126037462209548033911121932204995630856812703521971824808138959828906971266293902,17886564383397343939561572667080221888380674194,13630809339458529109255876914552981,751327671079381300143742187551607743700505094623699094,51428001000310061160661385376418729400843339432468774318776474,4763885865754938757151812821159,581529036347038422503891112,2223426150789818021915506885911763913058773324931802589961609282183011779188498606,68633035741168917032844844383513431610988153598516998030857332085835854619583692070469256398600511663,28485105660880857211057,43830076421878430408883,1312283014171645010603763804699612133466292,18913215334226889645167663849805060888574828726,2183405872921221145374754581066607666405562,329669071140206928759258548982798360763,40242806535665806539512814411194557,10129301660118208776465854286887621669600499409033093313649989534445904849261624820616441573007196203403190462,40242826342710419728417925237317829,1786187080529883188087479738195349457155336788819517386009637618574128079253381320,246686957703817875312146407714838432992584017774599177933176687146013472639997892903411916,40891873363220617767747731477668046,4697654129345482414647286756104508156973413098889928148130769184058942930255142331220838122092673106457403600,18824324433768419273541641257099473,101243374644417911974773002724885033430912794861239999359164701,1022713918945314050107641736394568036237880120226928921389933296193319971201573187845534261534,41944884751249412695007446593413408,23070623496583703072675683949864949706299823087027781803788735681123087225484656877859,40891873370475058327414981573386532,350936555664548598312626621468933169446,8000285414401860715089950030662584974314108102983365362520352539697867492705293153299630596612831466744193319,2384868324317345400682418509601883326980394,372869223916712185822030108047088558379,21156323114612010765092119473953944496024041649184494391823553112714416210193157292066382285198463502118382404422822951133487,319034922496897067024669129619146809648,96426091393336794788851540230116442001113617734973190889283893,56692904727664200689584542837165466792382183121336976394016296112492967718876123839436066228138261443874646519654905297820822043717652965529488255732365936344703289,95279745233217432781479743836054651345720765202788602989391532239026878234456494517753850899122876926262679684614466718439421583040776249668,24989166674506431271601809581187397,9101175948801506881913290087135710361884642341109017592040730496902842112426242744898911438621233799364092253,38483127561230679347086008685395404930521120706625920564539373857937352363073447965022909368982776384837286109541,1568460177171815787977549467101376294105667460831453544,1419776811216977822049735285814278093382541098538912359937360391670687764916599349670518987933577432832183422181129224785890227265902,7703228216537503137991837159741577740267190853857979478260876480191726579169148117062143264210746850528686917070411130748023558905755898450147603082674677490044,24989077542823602850340397254484349,13756991070404423017227101330862697636712254189643585233280,37731410423494065807979417208804794762719450353152838317181741972894537688871776368483290078375205168830514045318,780532045091944048019688710721229617168719736676204110530617242853264033403945814607853618319034984220456207526362526306085831677280722088370687]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 66674420184303926996762608294152862421195766310391525134822439223138144997389307959213729966687832529950435982480906786006771855449621557337577092815812602572164654277690340685245187570443067311178525677583728462887408350869894740928933528874559680642694816420591853506609846054974110110729476825311211877774345634206969489309492307252780933825834479113695268826824003683638616736496643294148202764286032731438009573391262228420380438759256786954324146757149555485137547086669247329112023587034924877372909201401343757275340850838546797026416828772803864973819449933707064015416365355960452286462692335413342501567775244653849991561666405789212189501138725650203370055924672113848989212632532309206524391076231478738860480875085872757885773879438781482184155144767889298829606169080435008903764813405082120288540545249962744858041646612650917106725901831717340111863471060696826555007391345020669231658787842463058822407508722803588008431853571077922450012410919968709859109460928838621217653616909232407050445646399926373857854669944514695296463998151804401089098155566618566341470272182786301730201161538631450542367135911048538130436851729595930119114589330312752822290264654900949479304818293800438444714317057059166499148673791837442638555152389257594164326972303594005707502762210263404898969387182744699708951266635129722685517699776370657518169978954845994376946975782137121363594080166107724035468669264782225971706421516254227525969160509517162830308670572791144001425459700943957026801577414297591846377936617780087109247910846688100872287409725443826609425398102578666142436541536292230421060167329668241837418948942804827185012408688602851448924841588966537907142469839656383195551595574196430039628035573833830050481091982399150106752502591352760673381588125182576392127097116884705396637988574188982882800199868572104265813960217043651559052870334150941073292532052682999059307005033426463246914999706446801171038521667175598991749050234463843044299300662317715196049564928235624363490532434825380599478702623539635093188453963028469654710954999150450243970398106623660816511119564389645056200022913130697184724636557100829472785333777853462498740119212553130868337043172299520214687236626661045180583442282928784216099309880454901809841982368769299170510172141117885074260330940987909779690922493009058226913734104054466878589465326963926306101662069627098383072294655406371318304874677684610194888503117704129982583549421697532009203181861500335643170969144874516942642577400127401185086601246795857510587853040364480668764129743591858531007403668122695962247207334817979736628842974911805979949789153771034161661879676391698513677470022843229164377333904341900022599829761970730910274787994355052243248627706687513309050908831420086622287693271956889276863658386816598775070388459148023669769345782359203232864386946034399082003110646993594319519080410961593801749665142675686279517421964776329867947932189445969660409767510584926005317589337976955485270276574892)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2816238219797815316488730950911248743444802622928196020964259724202498901063868967,24989077542823602724222016844243581,10129301721361262461488886447926966461707116143575046919323554312044900814253245554517046865243716404453581450,562241828791655768333064994847897390960560511682625319517767233866853617286641878950302040860243517350630,76364918128798591289044153643445849209488525452487632458325388637164172779587766340665337945882714010074688791277,372869223916709767970390883186785657583,40891873363220617479585527731233523,329669314529125799799556395602015691511,196739374185507006538154966090040582905,5350289552529531642,2795024364272806888442333071165707407817144278546047664344255180749483665411743411594548307781030321345956671478732213742816056582907,37635699905995768013569,68633035741168917032844844383513431632380717253536110720063317764942744007275481409524897432163427074,319034922655365482344411619221690131203,341208007209458530844433345163799370401054452069587946998307249144781700976798379145361450087102591884461059518042544994964218636,5904945816341846342780395508708141074579506973088866294626435203343119,319698887526994758835284775178130170642,40891873363221060687834255539741459,135891496264301490137290743804805424232333527426637521781751004042406790618463973821959799574257738518,334986226591498465050957731244659188510,136925088138803773603784224473705390881,103121794524621152985634589544299048254246630602780014290601531271817025073550488219221290039316347501879369215783072036037936497612891577269350755214114,2193831329389110511690898013191280312675943593593239875926508032043531592576115574,38182514110632894630526472193859709396065733010051925122026471055679351979305662257619478112534599770547414999927,72154567911827705982028460690208469843873269956966252162393346409208047145501056031061405548440202909211760796548,40891873370475058327414983989306292,610768827454537921856133100969434818773486013051240311025999819757733522311419640463239153250450615853944342480790526,2744207168724432305895485451650792025760767]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 678412867205327283983851135966981807504651347805057148750340764597371095827708614418237434450704431269914323195570670801850743393266155961930728660958335907691009519230373814926397578590912845316454026815105064947933448364264611217798145531387969217243293250875584740185963923342450002911186197895702246390780634656055016496724335870694228729523542275781825984538447933350783608524438048734936094258086156427700046567176154760671245688355939039935535868228427189205576974202099744911628231425042655717011810454176080163912995319730934692106054286206379117869651838890523766531482185524816896190873999065901800704093474226920197873075133200331552999891880760003502633655582424256898232938558131090933258580521579157090464608460866637527042620527847518106958957261502311119181656600577125735826803328023300773207273433829100415046382207047535132928374356370594908537117529192337336560520001930863539762577114111002279042883494191089715077344707363972315477231501412260292388133096707791978182424400661555269567229784222549208381758142856788201611754983445278963473846736694268223246049682417309814105544744277275098846502397782914257689141611756258101553838898921664743949612833579328445951913028625083241310743521262886330939081334109128053727378515510552153807225451811503072189404223502502534183750618582117415567860782393471108173305695930152812966973846902236154893804670205397698117964905510041514003286321561348162144243229979722784031424922947276639053111457945934253580807377527322486145805598927617497893780121710128965819550376475297808601615241523537637419693707457614782298951900903747910769478880713077685936628707428171262274056230611875886986373474102870198927333127563105510412291534860368807950683420478682109280427881480240743859584117441749156734867278987520233736656113756155788728107398057940838929747328619056219340311969761573086193710404228281307429790941688240467203878543883176157007621149692369012332243472832531703548944707194994620449745382293144153745130329066407154480887217709497041706519510997198960019550911754737268288763786366149247860973595136590558199396765061060616406584972965311624464285986124935962061458475348090661936890252133333628780020847630416748280866582404473707555116622862352926721657839005673339117222846638241815957840024819394986283039497603058016326389554157443050083389123404738321723554582561888064252839791838239334414174013050546156745056137144980591215713931270851456783499837645468315943721723447740964917881080295782365481846489211645696534762560424893824435765400580166264702911974577281750219156234541403212999188641313151912110101351375049576439010405889517120285855898985315626018329424242649817469981659780464230900831395725890398383670515742570352626049374170605751523595688477417273280075408669057517926792174676755635021041363746069129952305992554867010473996864450241098000093599512063448898738891649416098704245285567759124)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [73348740446759188898844,359576863383890665794647245082156147742,1236478550936798699897260677597275572578556917150470829119586713458675761915472969732669549337790982399010,41070684624994749553234662569486685078466214766944108728414495890135234594524574076633307141799350513664931401443415181861945,4605885061461677955075612452246679046637494998277303808749022451762067042587400673587194791799734060280030337,8378056122241039152759440599817579569959119844491482105567925521820987205068780860672374060098808,74556741648316064614894308711607127520528891810920108049422198665441102062310392726273750270341664081794467734778,68704644766826881065962341090069484306446368795966006848890112,4660951429520616967361521124248688559543548962343942740793516800556201873905298899765365877017878440502732033,138078746972783239622181752173459936370514228683623494248555252818307395046241960715634907522011768081,24097285393923027820078828769551636,8029183033558495874372823995046253239363446037,17886177774103585943090060705886444733916783894,21454297005868485645735775629510182574873650455,329669314608361218967845494937888498969,16054300280264711700707668988290416916990261034674902877310965943838972549458153473927811506382165,5003421929948979697131156802143761822889649923576491381917082217589032899806572016048426946232975181890044577533080479099,15822062327619760435636608608511432,5003421929948979697131156668616047605253177544091438901480002345285388592562697944220718278194506484074024835717856863720,23729359548308867184017236658031531965262407145,184593687669114913600238783806518635918273788308507517052449367175125098329739142481608394699601727395916429348561846761110852356707482445311]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 114685961309523335425301851939344516259651213280814042107845311733676113225809905032741145421645300588824903353569956356776153731518240550846853960458039818057170957151945448547002947075659212633525690965878046263514198282857242489376922710374527357555276512000325248367917347859427881967003101058708039239015634088591423899912463128518655333546384200981758657029664254737687727400157349001249377300192393805752078638025856597486261930136887559020584095762626916724691836313754032178807796727267000239198125809452794251303076655987355214635007475576927573691524929256990210367623464042496344537050027133065638287606451684768144348874735532605924001064196196303990987368125382689284792160289987922383010401286976355932682574134407994965104378824636760262141359158325963778649246279539336943215624402207679366806646421048272175551722681991949303568584101845878894714412271202499794695682406687579618030789967729450804080143322339446273895238551975648408024779554645667949124048146465035104501107747529546307282300571199887742462076827507905333657126946152000798966777259981662510351973842672520823524930348514800541846009600004603531162406615772267726971026512504720136763424017097825990754373669568902084299668976402040582737749857355521589185635566820040067062158338606102153390959773656014774142860635922042064351460469335155913395014001191254924772703874376717818276603612661099238983292307565421768589883924593830793116131654294225945966644909360891850682620180296297360974015275091852070194295747271038735447389757862967478583864043337472555820906278571713867317792657321079242299359277286745847295297846521079050733212865163449456626679404504442360938455052067074470499858799205821125355207527252798695868651189124945908894117005055098871970709566413090742688088806830504476873302950460536489856064771109163680324481991404750088511947467017198030437282212471825075252454422163196541864122930547303327181357313510812444290176201838466034571856372601885627056995340038346842632040055887454353160572986200546399357001005418805886461143167016931083690941156997714499095102048151293235660074700903709024025691620623604146278785381442154968524088471366431905406908892245039332897222706080530380768447475157084965091469953535045401807865194574966112259741434642771041195876481818982751147212187716413114416418154258012315896234645484223604778457351376125485187722515412350836557830814069999083071201223973237403562156181286126376507206604390165566358475400661361848449670090644025083359555907863001112568975216857388452483198529705892666860115315957990419103388537398695500918803758775170110940936961607283239477827450262937212027244896825631494440292807430363646044106535322952504563014798797457237482609130689951740882680440701091366978426466112373189561021936496658045781607183982151147586984444078103563885748052)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [74556796699002082603144000002980941612320803762844784579873116972273214651350794463449626786929571204625766393458,2183371310315379143443610926011524602668726,59180181741680965494484,70986097948855078528728,203531944803308278289485906805230477522285860759283,74556741632637304606968483484723938430993002458727251276421928618032071912912247139762823808694715750598962161545,38483200975587119861358591423056546832630153846274773850744933861026002216011454470354895635662928881872448006039,2750759126249028299877290273211109765492383043629582274334435751456146394127478750657720510835268158505525192112279739235759798364145,1512245822215428689171125061763582004364887569332668408620854425141722329266316066678858774336478184257854090323585625507294105257225493265098751]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 507751447211228973012158952590903015185725696124520450758085452868126497350098336361203992782126226629900452525343023815083565309394211477411123136740238656087223152040494346487764121962602275249980495774327170792159193693037464209358412953723284361683294248749478265906227771114529603558537959435081898177925391931673172196390890924479597472145759650634390486383565279453169311685599979116863180906045572470253640130460620786375522633673106057857217592319397652545434487684577266436079786677716305226992382619610628727987929470977060430983658818054089436110788439400800618981602156573301618525948954314135141296546860116380059031147762801073616451921250975165389921789569590440451220297439588147754360511894361767950713958013619346295371587555527047747309800510281268409052967197235852187985497880633019414124442611886977682084345708983824827903626246784412162549934209647222852314938832803768162957274517469195610688070918708684632594120366903566099930589884363907636527057660255858266652194023041267948112385914178497957712302809105471888727764930175088061112752888333752594546184889319728032823072947257481395801764369620556141208005115787798212788333664944102276966540648486310216810201618532284669971641836910793721341931387730841397393484917398009636632925015317099695955252304032633720736311137278319244514949398962824057087034671071297330381494021866495926751763645508047386178934922147043723437617037556279303374253361129270777200521617852245821279444158086680298133447916550727395954342167584760330328435351891851526699154342367068452261296955436720485269378037803522821055146480156823079139527810922173495118070574166888113047678722763765024613246165221710934582873887197056911722336407800198284167927092360681240151050937759981600051478953226276677573665320702903652427840182386016511132341910669655007596908109980692926185432076409728165891153522522230153776724362945966101242324821684386794855173147968828291033847521394365889269554134786999233885592148683671207936169856958216543607747735003097590972452025177982222583731978099653441020022688517273061501803028739995655250024491141253925787025339842549250344484624869057018039251272800361890560349472217184506113085878538974323940696892376913795906810062025715922791639388947041555446921565015318771426907428935881237801728927991160629139725486509909558960785606835591066725008535106111074514579685540806232533187659877222150178699535070264462661607306853712922270080033280266952849077754877882232538671251338402166711933870644049760237208926142120226076853449612190025193623967608071946374774239308023954130534860571815885864499309041670868457436273798990241391075434287087161220717294510268930378452786271817703751089580829511632859816140841129653479097704382633811331601678438848039793452208382376365575441706051314845720926497192055813)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [40891873363220027454017541120993528,562241828791655768333064994847895844928904353995497358736278921974589693497769767088176863911466753960392,68633035741168917032844848003893535757922894774840986173862173092601280944551973521505964830526384586,329669314529129430119150407204417841611,329668097554835395487708124712564959692,346273872738874069443287505492959898063,291121621541481087080635359723494517201,1393965402523510928969375968092593095387602,186104251986539798367041493800747018707,3774647617141430687345939387986394222855407720972780485351386839624149,40242687682544654317584150162844119,11419370053892349851777885149062067638933924316,5566462334643317213,16876876382452667138984182544869855,1980829805753255110659413223904,1663917155695621229155599886817,1168735094615077829624494926306,38944692687610242995666165464836579,3723874771756449844852794632676,38944752108731538506195392974039525,4991682551232947202725259160038,387206414702800326791546763741090192149752910624536382534990379072435054455271,34401432907374064076706435741002216,266529037221828753096819504852919134697,449626692154111380469349695591273828304342794720390529471330418179825241434602,40891873363220617767767522686970347,265863855385792034080811748784039537132,329669233399488597660505231784549034478,1022711928984501857845036722943120798461184360138033571986719660651310554375507015458177427951,33512928346688201519175387091823068708696875959489254557980553524192624608503864502768,250575704163212074376734539846481193457,2308742106228868364888630174505692302682611,126832664879812401890353747268259050772428044896926964833425056856888512950114132521658868,153193771121241555973093264261629889081018710844248448687157339772363638471432047985830389,185632118034043789340420428289397000589584580487670,1436860731144786825977555520103561075094091675292150263,562241828491282591406747848905724815689420764400802923642667916280500908658142751405883364713072041667064,343779079565163002501065789906158293877539381626850499723615182944750413130233,2582558973951661470348159115472893615237309771628856145654672922180928431479565444886351451715919046255487345970320517626,32454083908189515948727101232261627,30173936534542777943367015278904466188381344552646381930200303204618947715860047342076,32845135913175251261615405671333428134318854580611198384602207202867468409301058988542,1256644721736982468916006977411092508402877921150834476529003073934785028181135785530403916401141743102463]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1953293817161630287786790051613905305852163322688072221339615310113956073586118277740620327392020496050817945694237169008091111559449807217241458274556976192293369884528396912324923951964561043104118643883683312092673426378359505647294269451890376363206746824953620118532376173764178576058548914225713428864525241845147134427828114809532214941666251256557856621204150125948263434525701910506243995984617983507575726675489538969869808253865471963489623856704666154122233169606081101297339135739362823024814095970252665670186584739048953333439267469288818184616167721314128025809990762180192955474853708240986398233295242668557209130037619934176312025901271753674258919576562624495707158965769461493845095656319739900945534045457305640083494311081825230639520676584002228826835265801458587171304719910089255458122443899978043139494119265860052995231867271333839623373143137581101707494404067483007560429185363505565654400544564612107149526564071510797127902828728464026541692473399129212648885013129352314675536261060480206798291756062526920021779392950275982701714822370171885675819899363202964593617109419249043474546555047306985558245385429032861031844456108320553130707491658717330302808556052028374635856389143169883248801992783838178849342075087518685636633689402365076006393594289904486589877299153805625423801847533559928771459459753516766448349775759565926444020050492541502989867302940396293289058743482731796750878902189567932354579569216176079871789144609264351452393924154488817728156760082617877969182068006710075210955416497778460546609573990373215213798009930658698289265636952936411671814480658604236915972222405175210295570042682241912371997370633061989722329300805258526218493590568144612999687385143282392327150443464258446763631861982491661644950702201576513296916500823249124789840833121762193056920810505462936341407859056574044764485410626370004776414279900827302670390131460839962959975460682975193093557085942297673361438499169880625943782156374919816653988036937815168084880303953159911519053670809741368142469073242781633778780399798654542800229670530889212627218472527579112678336523971332937236588324992806298888145844318095966055316262161171987000394307316942016696974686062411375165103938100160231796894662584870434849752745331144698246832974247337477147056376634263527262605665292800283013010611145546791981813139301259129841819945223045400149580378341992777289262100515024694913649578528361881151224412510260936823330497623083049984921581882065168679483564964640682101236829706330245940716150510105480352394366690635163168261233000848078855587872740728601677009127273016728366932324307973485541559799173475055738511474761891289325232292229459167284661006989533543649360921900967333892764880570612448939302503600834097767184387042028558498651618408646442229446360060750024164355703916484466687303904442206922052654291531955370073019116571350651780181939700960975219987780653504423122534166188820773304289623193635004340720122105105517464)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [16588317413085965295142730706313654676981570373509762872227349448584923974101020899353251598051842,163514597952944919420601222470877587973,1393961418734182002029892184168136811424263,4039055160263650580879459015866862982406719774703708202963865987832796104647780873,329668097535019888836485723184371870218,271414325047585207753357774154400318862498991094489627528947914372697253358091,460610477334201814514510350,1619481206735886925697465799583976506983322694540405263,329669314529125803341727607507075475985,329668746621658108987289276138883918355,330331413260606753860249995571616229915,3050435385071585848581788838432,19554471383336483625744289860430369,35568799742263810337315,329669233518336886060999811320738490916,291379607488893421475080747,74556833394979938611170321101523918729517776007968544395408202297035311683132720053565035542105548415628235352820,1860302161371265320940691247777362886325530710991747426796349473568033505907157757,329669314529122172579159477174830377733,74556833394979938611170321101523918729515456980721546165136075766038618232911684777067115982148030805893271628626,8378056120748158817485941040593896679134724953177790380903198198172359450076918430886423410355069,32454242386275208690027061110647680,60127296004071591878024887745273361432958526081358223925976587093047186217399107977024459430045924493217857907603,9119512739005315985932956944560302910898612500827646183401417959610947979537451890773403910672318684536613783,54886070819593071673853597160223856286978767944893406576498759982754835353,200722433813182684585020317336536034206,303082807343625027203054713208815496095,247184888090974436912170445407906148502672724261204456407442903285205869280601405301205924,4922330094145600742679947520935,1559476325536706956880085434000691600414732142048816083,23240082499351243571603527664123374947606309846,5392359612334576465378540096693264546791311059697039996910724576357337,336462947152739776815914406606274337667105371199155775650129106539096770219545268312249041276066569774215493887043681147823434724,55905265013384539215118845459100943863873986748943100865562082090082730771618422308459661247001800044342271436781758345784901976246193481693352338400754743577259007]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 4368050987383227291879432628275821260324108229203163387184120082929359321291550602619293354487919989666519426481238144524445019087459382610300343695285597464206813399482016180078912909639806134267125238817297409056094662694966377625543325467977406052328094350675201249542900358713662407435905687288400703449736015588834540334372754280149478509375551893539603377483904590663530608332524695823923407072627335644940952688643701893620859107586268930631521595269328291350626786134041371255725564239560060525340502680391285426379281338039695637109812572418168874148409683175577877633590792285398594519673058797529207344013355085433390959795580537590486909103153181490884416617765846435079098117247605624341468244907395220282640882806333831439210444621064267329305031803847656278709567531748408573174851936892497639748569635080400841812106893750512616397328805581996965630966554749113310995359485139213764364321688374923597893158469059095014032325787761302066056827140392276603672640135755724706897531522684929784030500007355155065608563743890827839192989944571881598665119032617745622133417909717543065514505049265565939382275096391234563300416222911124207668612567494029819844757980729615252902652558012246925339022133990114051150886000709988028670794788933204701722714206622226445832667427472541590962844689607698751133554928182389388787618052379006956404871765028149835846665518128785984136706870153349996088642531437414365274391000166787493063205587214547558875569720771547609321526208316093625254719128886472458133399505242111066883636549517167445642781452047224953241324793879362289225747892390467110173287106745438226965799564502201296746897870669317260460325272629709565381949528766407391351302817902315468638519010053680411942100186498554572741552457586085448695329637897062319587057981718205437348604195283714049146457210837471456657952156641134907695030774908342932536948692995998036818079442897593830446907437958413152255343551704808965896773531413368218876599531049940009329182647356659529641012084834406609161510244811285041096328414517051215766777476584659448935130605394653582568995020966483399440364151557553453846280307381288057471831573805996690716482541969328272391817900167541936196553931295896998224710443742580080663575412200585415966362829469847607549408357564692205101906058150104141567836854817759193834137294977548897738713112509562040667630393239912035982520601517190801858336001991799324840883480816723753843389032762362143582858909411416681140357230993071915166335517885548572767161802920579251367293297096984206678992889703713107465393586949626369228009335788308162194577107382020035354917292208853451949443305986966548768107354784043059583479439439192278593418086314959851558622551454982229869103927051911021232315443973868977146950462927441266647062998811568115745685326521071469713192368778909781579433674510178009091905773385010303047633216706633655943367985793401069393437447180499073384084608982286678405094237106608655023738844552592093880520641932071321690846027476783284752267307657634384285)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [5651866033720588953523324229098267781195133552107930604925962835913151152832856932458463660232624032188869810,47266407993762378538247389535451122958976349185947489127912587525616053428,4605885061461244054184468437667978253917432164832857158270218663182842646715232493456947154891499207087205557,44837128138667818702728098604225411541592955224408189084823168805182647485,1287202962679106736687343027381430348498241142351473855,2177967337063076631512812200124205299674304,135891329333265363960459186800722821219244785619194000403599527404663804021559841518630005024449735873,329669314529129426429441286899326528708,11770978615627803129438920995068219373981484655440405998792,135891329333265363960459186800722821196206717406853681672238572542999564128885316313940784127538212041,23690844888787910139488164185746634,2931723717389609693915447045323,18424843866685240174436581136362315028423938747140038392464833415309424614582508964054910961724623,196739374185475576975818381134271786194,2177945402286018432688543975636191039466707,303084186705946492017031811689645092052,59181496882960028675285,369546153927247477845391475772064574680,38944752108732128802005751679691994,218009618266481635195353274313408163036,47266408044775430516546231423198380848001067942260623248650459679541439709,32535490886282156347190367781137631,32535451272199866395522819577621737,329669314529122172579303636350887537898,2183421162694481825153808624271157559078127,146528742234495465168516564216841354817613915663605,319035490404374431752142273748581494007,857388427332496709027439675034057502127504060763594483870057999657,319035490404367177754430598042698657066,1200348478580439142955623220303152425773846111539211567,2836860333198951833028914058481400696384820,32535372024694096295482384353602871,32535510702995077220152107182271802,59181496953337362787643,6686488071034730727225211688431291886993471142118936824923054368369980,1524593286639974212273813696956225598696765,329669314529118546244638725419421936966,186104251986539798366771284420174458191,56249648666964955283190663213834551974919658980390338484612433,61874618158367080000898047740593548871508955973103887122017620,3228691499240032483407235755351,30922425518609878703757358886132433648266449944731013767339373408741862744,32535372024693948595429005110816090,362782625226140688947244728763036526322141551681208617269081722203839054490972,44284988430922765696353817271155918432990357160493729542351614097838583140,38944613459447729001544549563116901,32535371985994301220755676321230182,319034922496897066876842902878543687015,181244089620647254530402479257503754628703964376427,146526913900098145605731018747100771460762824093042,2183421823008103746486104850422914937990520,186104251986539799547633121115227991418,17886509914289935764101116253646355398339865992,1200348478580319342956673984536799229535888838573993360,17886586168116914187761725355546798416250056083,898207368608208067686782545502376570301674117733216770557217527409451998821990976636217284036532900048330,3971603029619773607277954084300,33138002907671425843302000893954529412620573377164174938868422937094887356276829955182389854585971263832709220456763974856191]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 4829798621801399818207035643448173380361485117626863388103371660327463232587752230649221274944390271268766497876461067026779751031874609359888366150793412648574549986508481673051905130596260832210761888201949067453376073625737742175311093876731880192862909696454142602746852734476621450572994641384053598530252637323845823319454682509895334896819414178954198896253761480924478369357311567744026794562826092641497395845553887797612795634880431455986144339304024327151094698361904198779766282862085935106820427894510509200950398090840427994592570952901311467556315389249463973484076258504309602242387093345652269982298215595186043838535225349932930204014695507261975997658812116962226633240015515593723994070354631579257067147962509658890714226508410472510013705562163148146712054444096031901263444544292465275884205200914366158346682240121534896519610459233883192544589947361778478035040650659075681929736370715137495939971330868787117732928984135377708884627329922826812913517148166058398737279583145957451000834827622513708148234047460284861483254278835859898865213067409019275224388104514012750835732723037662664649147970971568074651587187796677329038666893561373511045989839149040928932261728257382702322616224065357621110175476229043503761650430453785760424710750326173642963876176786013692463336497077363794998386226393511062771871410359129482203619271233421905309012499537832144865673807443511302058072844194742004146880418512836535026415296540316128521222589836878735580935959750358681963678550142990855612204579925833803275165905605918226548903269230057859555058860456515416044876567225810985555280279506915036227255447619155203218722425108368486972307203331429152820442637653826378221807957788322478605788770931709160199208512585224131938620368990884618624616075947632163087550638667881931902034177378394776158960810390617476642925226080755968817543218324247705213188280976632234066321149728578599692146029836748091225104290798564931355155718636289434105825999788659438754194101345909648012849571454106119379484242222956381803787971969583736871955679920150208577284201244358952176340612716471642502908976701689100795671879644589709324040850349352427801608597361951348266705223166610085447700591612742849203871578709281576533516123954402823408072260956639547329630220442752183553111295297829766166808711967255625801393917852310606812020466956096097496525857321889402139881047844325642104271917972682635842392349017871538599265776135334690141927345414063600377668068063346873414278714471588247609802635285022230988861505432560273221082097542259151331627655175798968949399526241694507623222772197428492090261780217328263986794042900734934238438481905732701994299608199625414172771922767949557892207707089292171243219445524601548854435072589150707777982880440210310375100114285470957820410379356498167652193359236121029667041244943914430575388039336610178010120998120277902572263533464041414366787477986515358152747092438913786438975920065252588898352792673997980548037567679215955027698589177804097368499681240040323474591623771119115275249649)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [13384332785132647569280602715944894705737741555768501319843791833579582400484420138007528648847284,38944692687609505233989608139665333,3971612700288460761360822185914,1633827695785004211485224367310276103198061648549261529545012579698410479625086088112374919099,3171994949245340277076351088531087508908408381948304128211492815704630226997227453,74556833394979938611170321101341704558168652750972056510393211872157496534672371776423864158649868714497131261891,48413741483327404956665049369914151662754164959338617891205084,41216391921714895220887386479570909,38483182627596004389643713361705377155636239311696924488846233172879150866606316946205689806618651375046729248734,69453588567981376757644431653902387704407830133203060537045885682128345715063646048993104856669597664,249915472591946875247150124504850411489,5392385945228602027482230688187252808048280611033992371679835797860322,312791155722771952282353936208149934332043741982366853451158298947089193271909054474805756064309485061648012940521452,312791155722771952282353936208149509225009693380367859676695320491207843193227431447265560259839147146206818362044401,168831510045045068215125053485744664563,1393965406418228806920848739473544420274164,186104252313355967410162276468569419765,30113265196890408129706148570313159601477411098266618165728319233327306827930299543543,168826560047588797230282430897650970618,8367245192960973109186223937118748466414227736767925340105800990977294924503496676283210219043997210974367743]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 408638451715883809181174278668002640225993942503503977608012282656892674268851690581043957744797215949913446483936842772739337507855810065773346296301497494709304979058264647942963095943460522788265677835348773240783227163086461756050864859063795064979303874514696755541459838353538324781148663981995444572045040719932923045822106810644620926130644577464415029402518645509516013209896325946496560891040140427226091298172599549164869336466685751726169634572402078800640515388006718872458401695557467798350822683495969831449793332731400741464927915114474848555938707762156094112146085458650657439592818158051594936147313199639679012399209996087608185110484545812293315750706162826609751788871268614396500214514990763475840040279138812525574404640852273070174152383364543438439851176841187092193203669906091215143058001818899649411871604184843369180931051640408953304883574517088041675875708460543834650415886419978620636883529166088042784709878183365700398798276816122089062713203704567730830472095956976042729301227523443695174093619212369714035098502775913904884926554590221507398735832127478904582252411697632012746433054451009239053204774567438317061616815192667972050027582066928285381909361210057742679876693532386173210345617101377404601262084876940998244358668186474450022832085312507625552212155358177442642749212533241469464023102572467497992479354817564634993140561808615654949953240085963852687104886281758173717975371508432423514476768627605453688686449247865036375851150660954856629448471088956769747737106910690568855508332188474360003432580052330430080469686771988598306398733563021429789947028304882645926278765249907932874199780213527006279733841221958679098745220446272883280644046824012734762753613668329897670759153854943686364315174824519390263189397167701728402224138401478600275010141773775389709037962945412950664078566536123734896636026391046345420306183270138120213028747610384134432501319874647194565941969039554286415925692132652676677309676751273779811271931385594441591482892980465083803835119373232909386518231610173539032717588628810032550245106648312310497353153598422033465701697063901707196690759366833251502033099718721528113658645501848415519319514402377797130000826894911673026373111335377586890501152416653589291227512895013971594535253191958811231981328880630538091096489216390028573981401086827426372799022442074921622344526857786560163351133317825643435739322142540521728910675878737648649531955445132478794303166279789597826986794721554128482885525731602210612573343716374473758072964076565486467929458161423487962314936234922444070464999868575986655294090587567645261594741578794995749146139707664110907445902452004035570060979496741876980658718650915837721089017003646619180679371958287904081163394698442229242862734961141612697091899874606129257487438629582473282890787977767380446015090094383005589345814282155584)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [68547206493484546343818959160409044020703967236699189347138004730278430914858886442728642446361275004498811039748,265862475864992484459050771678291832860,307102726981858095660544029,265862476172014913714276656448279162910,68633035781917096833128480406885836958802055718020564872249157103341138497915581194122054228315844677,14286043078724464216404422779234362182084728928458109490439763315508839684129281550377309088264293,69453588600580916179345459023501418543640784236792638006807578918738283634523761979339197472481325237,157129267905164396568279178147147259322769961660598,1436839539058758855902695488711045253046835878170407176,186104252313355968738327849775657136446,69453588567981376757644431652025072223604195943472353915538165090049940191353317800883299573058089357,69453588567981376757644431652025072223604195943472353915538165090049940191353317800901313971567571448,4697654129345215379595180642962681163866064876163462296859142375749439952027363417040265661118056489887576575]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1450505197237215067484406713895683636408372138916897205031344850175667498204477603155802881367906688788093279739955126849870917848433007246327053646132970934563325952393279353729178780901164236836735567502266681503276888988182790192443231363345353811667241643176435599094183970985711257882575551184096159727970874422724059640310298424062175420661273544443723150390494864857221852861713768163053716278540009991507864746097170551440304948811243143784482245573415472309075914559260282449475653292374619009295442935907188285940194327432690186408666211208603476810996589228135228977775712239203903527333751699699909653785460870112708422396185618132070923772801117219104344241675876796014186988216889726864144844590459673938125344295006369660320203689186907685352661952840362193592672463358872360425348735393699330193625195978094516317436368890695843022801053118675201156127204437093957437670756479399956577404911591659068649910824254649659190886851540513285881124888651495057897916237663767848947418058545842872219391422138785766010711390797353627197118363239346969978618887226457865577898199716977989091338223755700985643102573275532380997523121533784714413162537455897416601437865191938149278828638672874998542874613851267765057235224877771670696701661242620326805377023896136229535715671315260657157123341898824747326123622857432210161248870594328499404526938036055789597390943752622252027842429954068841208566972530762165847859261201825909788186675612337496004938734591570706872146760156758615456584610685213531678034589561649653574539716058335287861089305836318042202138596398069178011094525150450333174656830453301126398759904076669403331625161980215371810019218278295885019188350740974935365547356728165350188224651070229481702517710728261716376809861763522023155137206301942783061984439109889114913383772232222618104783918059200834898575342933954099568344089917787612464465448446157920873848566565766049257962683227723400186575197603274921481781634187102994943957450755899394136368284673686243263544138895617598468312180200638580485611732045741304361664722718882017024359577292851365238028414845118520208731639971661150700106221802867301507631789794410983264955946771529754484228225942949069583923156548597939335817220622797037863106051947051617639513007766500209665231804353698914511366009408621541124642319262703995136360399342062891724497544622598082485661252942305416803440498452124202396196096674687032706315714423862800562977488222120987301886594139915805175286924576963682555807398271353835188406835988178656803365027278526116978011311260131905570846422101437652769427554142483789330542919413666850713665884647632866227196504504762527286573725991407907718001713438409448789558727283993982570233974164361319656954896720982317906822900290762287790073643031467169877161182187452292691938041239868589093785869052706904498858743209478274573935313080)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [303082807343626236128838351819945292301,364892720602487060701889076130604986895,16771684982581668903486276868553053536996569617,303082807343626236719224161600209695251,9247948663688478044022664099446428453808003272113221717807199665395230480501932863901740999987041391605821972,68633302821044269909566167467133035370439954819542661612842102875458302331250161228077459306597954069,1047161334600672218639912009048375192815238751173471889361804130284348665293245116731556475414,44217594244782757015150464736604695,1110982025155968731461371845502427518911395887311442316228678769699913870487012613431150964835274427839000,43242790578232925607100786877379097,36997581385003233618575237218316826,8807596927230666313321795073690188972897494983800751872213834553197603796349078929622666348212086308398543387,8578345653048706911443511129099072412586838197080613493788822604208813548516154299999222858101276,34015055007924495845621455166283370584791917464018465670591795439207985693,68633302821044269909588405881971750344007841675589018814402515423240372830142909913497214229258809886,38944692687608324534282503429567008,1655305898862643779016312449829838001588293648456888868,36835223056044292600528628558705190,8378056126716948332332327240215965792345082927444761029433162805010556952120203512931639672025639,6863499027326022184,40242687687380357523985071750001194,2177967337063244991358155011841591580570155,562241828791655768333064839205234291604911856021626032220516734274976506890405518340196735125038427124268,40242836246230291235576752327111213,157129267905164396811806742675367267000925679006255,3833336258499444172039008094967474352910701108529980959587144119046579747830549979023212366850453678138969574938280833584,274537787584433547290782200488399971501891009588885913215388736434051922532578806058201650,1021432973347373997327967832572120803932097165365604132599504611611104961577916243462534436340271394861619,1110982025155952435173561169613737371345888612286153904481529442209908781363417778380752858141624960660020,2177967336576467142736480053501428396208693,72151834027873618438732145243852182924638487707607844134379292721698288595940126947561088444604406319116602946102,9926828734057836227885820900609247815034037744987056268853889392022666086774333771888480475135540790753866295,1617079634949045341509134722132554647974459,186104251976636278052488242220981465660,8578353806166694545947458803280648810369012174592457923717945671417790599952779847109039219651133,329669071140206932301159511926477697599,372869224233628463099340224267045876289,3724022261296792683166342885955,65838951576580106188559981897834304882527663174347832002711440281616153973605544228595473144848483371470500770372,1030865046789996329949764443541100167526827004024144399356715006689513614895138423082089296453,8378056126716948332334137816988236961691179169710650470965433695196614542450403781216346776384070,1110982572302418274424285329010512278624576685275071456161153974457468155982326213370774482395553631154759,1110982025155952435173561177024431082803729523985946095328968651696148609550817546545968479758635136823880,9101164750077562348941813162198971675246880764156827918233346234364039558337962360688527843086290763710050889,32454083905771664201411451020653132,1142338451713352347950867603560648590601928548987520917940198146188585639890914680200493961310580666118733,74556833394979938444235220851437624149322959775566668829450098621144668230364670552011413509810226422588496786000,35569520192866844160596,291385508555258670204367446,40242836246227191659959081292313176,8378056120748158817485945016417688063104209619281531849516251358314087418017320178075364568969825,562241828791655768333064994832516876698905293558698383577907551658061846522855528986443744493588795470482,309095714244314077218284416913837985356623772026462448667047784772318653174968836231853787844580755076652885539402387,76661127549145293383608085307489859734333836649376487690118671284264841230395848687141529692979258534847093781141,8578345657028142735183540445187130676562726288517970958378247691975065228641261799737147734995606,309095714207615857157044029542965878826090183115125368966471359300862819766053603165406324891980204005764847993631384,8378056120748158817485942476197588250104619947741305341939299655467016254882716993562836893545220,1376997623187579777367508482604147636084280316687561478,289791500624486714044874275817917559559,32690634271340228791399276704267222063531986684382290502966167622601782029,45516262685145087701931323194094351,2177945404639055260999187096408658641695505,68633035741175383327810258334767981090530093046720247877275981217182710508514984926138362297004962578,68633035741175383327862137713874784578743736581245741961865646688671693482789194715085782688190280467,68633035741175383327810256524190993139787409745359624651713752789247135353769274401290228761018610452,68633035741175383327832494939030031632715302409083517857455209572597289498395093573579756927002456853,68633236047003971018720963978727279412152297111099321741531499107270370034358319635338011993117405974,8378056126716948413856291768544671203768885857428839471068021258583573210761334234662499149525783,1022712924298767107311553417729477480315900326800274275572430921180280944420108975990351442712,8444846464299146436575131735619240180519132215267943255472471286843392634421014783285512351363865,1022711929288043870445944906167582079144810330892521398554719880017612331275070397447623783194,68633236055153109570450203932557152064661348196614590818115552025318934292048680184953577439565558555,8378056126717434110722123045565347097679763899379604483214900367867870557964910466759561639473948,8378056126717191277110594829431482164941410959516274182360018850427714081413693103723910988411677,309095714244314077218284416913837985356623772026462448667047784772318653174968836231853787844580755076652885539402526,8378064275855500143096245598471243606154272652287250085294978568495105189966964995190152818176799,8036981394445720265514330386902664098896415188091425075135702212017836665015760867290759554687986998156833568,8807601409454681330226205930837769022102100802923840796815043206497466330180422920973987597760358805705700129,1022711928802265480650139718545956747367677164051158138934941064526873021811551456147317830434,72151834045795404131713286283447067921241073954924396914747272928479222483245864973520399404942384428509437211427,65838951576580106188559981897834304882528988309646415790958627754741711162492414841518129859067074576121470235428,8378056126716948413856291768544671203768885857428839471068021258583573210761334234662499149525797,9358036597256001456208628849732583194225395695534942891409075619910944300147449576222324929663367443839562534,8807596927230666313322292396941423765464815505194222765728328583050740116790742187064236311511611969653289767,82973954967674572971327805575306763113497980393319451588161493043960186884924898828418023314536877755388972348200,8378056126716948413856291768544671203768885857428839471068021258583573210761334234662499149525801,2582558973801097823924422246171136842773490905237283490965812010260113688612568996975265801479878588579002730094004384554,9358036596435782434414999378092894859056382043340839382063402290804084891451074931528037850458233865091789611,309095714409443733723498610580114640052151314588168669837100204386957521488042349918997178545387874656682579473838892,82973918249295441952879464409296585576338398096053364189997013567289372437507717602192120542398782768335783310125,1110982025155964657389419183940948693491339953588487724036664154857162241730332245045037346019424042332974,9247948663688544830286671485881733486873461541844707375395286168847394480132194509697594145405219923030029103,8378056126716948332332327239946361384941569591073359900149656126866136125378015026238831852630832,81320544271022663360445270069156892306349279791583592445264161859844663633335037548803857573239053466526317392689,1633827695785004211485224367310276103198061648549261529545012579698410479625086088112374919986,75759287197362328875129134369130677585448563560049299044978175444144152671032938388874889207098215090771393098547,4697651889600473181413149259320510396850616166130430368642026590483346613662069491116698422645179734663738164,74556833399462162459337685249635003033885152105423620375941546238228311034249176679751723720206982400875320947509,65838951569860871962026569266161978040823986759106125246316476018323133156822756881208311201479089897469391254326,9358036597256001456207137062185615949016863290238930306237273211636891734703518733563995128787214368745042743,1110982025155964657389419161698010174002541333983724170081680201896687433240077474394138532441650737820472,562241828958590870075788917055564984749634828433286521936676163888047857312308924248640532696129146565433,7743413569411673637650260859491406329653486149174918270673387166382626013394444781888074016608598390279877435,55769494351982263838645245910595315544892509893331216055559563083401147197,2384862342304091316116979261187822574056255,40972854390794690867549784100057922,522114313512661542899028830960917941713458971933351100820401286549906842962967283231155917662985222368187051300467523,522114313659465613392605361417304005922041463254136617866954692412067220154301153240205734832110977025976408121389892,124842764679675863781625461468241734291243353742875827295494994117824025558663776032011078,319035490404367177754430670610466091847,8036981392805282221927071443623287430214766571949868045943687834261766464960404081105282506307189287212397386,8807596927230666313321795073690188972897562388605339491565665963691328109928613054709137224163588601200882507,160190797796728435797595210324591784781,44495396573128957913192504893529201401800869177559731072147062153283324353006391374118390358154821297539286938446,1200392688558648527364878383194805225990695323034137423,3742669025702888135007270889092911663371015617582299787073503244207499398577927005,268701552828698917858388123192729016700437397129255877399543251743037461115802,246695396349704985521079055017112019228292360064128319176917493712670324808480439273010078,194754014082277355267317052295841282250810243429315,573443287033295711478019143794788726014535631897853505861348642276308704905691275519853889412246683530207,5449914955608919600419314134995306723072395299573472060055340320795051315665990999417899040331192985343603693,82523842103297013214725207573207147702091193786158455470979010981932269918565944302179218819784527708748746175482,674804001816571804779645180436583466044122317644196749864682386404423786206935749741351186090817637809255139818714111]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 92462767134070627249951326791553978219568439144504455758105546257694687468258144785264974052772060461182304975406620067294103773506575096797630486787331267469985137694907745442763724415842961747560352459730370532015063391687613502520285421667691409903461003488765862567974787844638606583406182014541541503555916710162007127837610400059314097622947777696388429717464712544067515935280100979747534897568790936193042508391334288825785740594344921069475327215346817867555967608273408081293886249834386982867858328991358638722170971627169615018409610326224549585124934052765854018398293914925015785848423447005793154479472743529031151893624568384350646269140187884335052159168193394763214014855519419877917778413423895458657337361788884990340442127382396079668494431802568562773394395403337967725020418634672882356453448165207481713274762674956987644117456553139328075811787665533542719826561973237346342217770198072195766822562060625835551937376208951135015607267516648972723985790427887707991053869372830169179204927624150829952563217069601205026788093479849724886418020655935537773396133861662162743897212943169396553931107534866007262344608623418473711144679992986069150589448810309818946490776207397362757788694076860175493500054386281718167654490437659916889827670643228734978169594054431129441106956525866878253796505666558879975806169083709420650366767696851910240511429294665709773277254598701507202291495926545667994585886041593441524374266153343905817740967679675387939243432676544984465312832085939450430134568484644421009644744901989792399279418419945335957967506385485175194125208284660341708793448948432256011837630620385103144374612822817117785070392234624966448187172117473185081743210335769448856075772013853570340053064009345552158027790753041596983954565157947923577887544022894673807126246645936999460744397531341539907387399307059770715183150828940677194341214472533332107194745206546353113152897805052843125633748039051350808071913288802253477521618445831929308778292304090775630510631956818398037649185121608600954078736702226419076549403691473322563566904783424420936874037574095906791107449755262347054683926763567058772055110430633160770150888224118368100863064071644882631070519919733773289925472512646446944555704336367637224623856106121762659200748273084943829666643599425088663198040890526456256712208122262560833664477414917161479340374657271718287214104665854506898301206022402993794341691625006651010547123961890159457108549718455538414555874653009866123024280801994043567719466485599574578920502212730746548963345296324400222818076247187705722540366738152187954045578451914528033181587420006560576164921255760602244725636341082778462163185807414850407757785633435339640534915708110924796878833826827362059634159707426862096729900740055395711353196505069840197088600684869443981901542094217850826971725665374924057904679670936625234412065730919466384213387699607926067635373135610245151022296043094895075754453327027888680553819030348922843989756060751940095833919597851273139300577347009793249998255606475426394229498920439462319728209213093219471773873912323684565010633548463588056247555236911135427468559719410514349492967079233530349012932695391839061096005280230474734902092604303387605511099680428953252697570622181941749448579480397858227888430957959242621299089338638299019431640341234654040941161991537518789049259311220)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [573443287033295711478019143791170112770968005474695673829066333636467147993509308744895384830508207191044,20743142959058267254161684921851288932573920856789038110016869117978535271965921828077356531438738318023435407500906116265041,38483127561227944849807662751003208145011920515099125274732178854570517748083721796324083780331323580754887292209,1524593286639964308753499630086808519587143,831060154455578729872437929010321707204999586848591145318830585272,287047691636026579518510366126881955495514098408644669429626575502219135700889480946393315048840439451755379052125622983544911292,18172360150733830027815610509783868802004917577427991514745994396172162330528301082379245484349149556345661101534923944734304268456146369,68633035741168917154350597469295397901766205183428648728727533196836187337175115846888623406082799042,566724052806725634188065801132746744942799582202201128822656409212479346471855261920458706877536169735621,16054907320466922136188643350529417187526970667929619812892687438822654191128837072551929591641546,1862049826903879486271076207451330690261555739710377994434578432180147965717286216830133220818,303082807343626236719224181391418996187,1210124212707431105541387664121125445699356222666746789412695366232699169274312053226228266461,2177945404152109065830500916058021631112670,1436881191855509914873668373020033527837861288543008223,480543578302142455318411285328038139053191887082474719963338880482,32454083900935960922952936200877540,37731410434693336765450525158587581634799307393837052941393510890588570684177835332519747112356193209768187377138,39665890248126847660867015040386479307513945191512516236708721183774655325235944789174380351927557784587227972552156160046591]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1194970308112331594588951602049360367861123972848957033089808920563140142643877273481354397511989490143306286841456094091049533598520400639358689633197146645657188675084853266505641441948609520700902213447416480047624809591735247589864160437995049272589523065526303365173869714034040928230439936939786185837766203565580984245881781716397498237350908622899130874839042954394985920279938035588142682221124025519786956487087053780618380336435646833806927731470950502497082241671543571212920416367242429277179718959503540962918710428936760515801103113659331888437928254033709045127868344802464115863404815999286605062145166925857307835880244596965552735181989930296703988154046753679362612744838173190032893628871309403374963284256584233029966169863042468192402296863842481447012191539237498708338893974242002915227882739401533097149171828349984041106976929332084637321166209883511325855610868343613118384641694231330671663619651928542857592744803785371900543896980710177864018572112448618490901886444535632978827915088976638010900431045886677671295832653870082160261706474412678657219082860796972989667825342313872911686603746493121013424019406394211262369625985685037115454631892161873992915867442035781795173012737379532661312734929730421624108756214237814076555367440647310541477773364330473068908447808361598839827087175747505039061708899899461646309547152945170693736093524650310123610004938240206699609418923752832117308140521898132284604110292424599009732232751696506469816369382526556662358886881606297218175600059152041916113472388973328125936878561639895574441056980395315771849774091070690866245615097424449603552988394190332185508117717191381481649472797129471711465315536228884806190693652666746990791099493047882159552045413901169538040106699545473036533456567876945593450482770191030187221748651363071766206464800698618530042347523690963263551858496655011328672035438151145921588384845078407173622270070666425154066714529610925637836141658333392114424409657379523616966526039488161807520358780318767920218639501814572742640010858036812980799484670841555738126214911162406759901399992406176920009165213852184467239106036548015808045250203713534878334327623502294680440369200452216991799376183199029215122460102712242816537464202756674886064164735222587842094973609284658003585255567994436046128936291866285981899305592137473448389414381228703701297673797974231156954232239970118438245930407586052181881061625123971441209653403750222744949817923544172256966513242373725120450135208226980092409129962625337635767427884349291998515520544967496095638365440203644344003368686403488221477288970353058000204383846647451294148404690778291223076464848710033728237407515553696353666002881488714747492728217442495168873653358509147686805772652984120906154013415498132681195772425411328672298429854682362485905297272649238425669654444447809642004141473833001686499005599905396378606854562211280588333)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [4605885062828776460626284809397898147233180695226818446855350463106425077780856747095173225642556166022215194,200729086443532682775623195612926129694,4605885063102182748257743923899418939034996836928629944453474246805440338015557504802326185457692009436395045,271414325047585207753357774154400318862498991094489627528947860329501724915243,72151834045795404131713286283447067921241073887519592327127921097068728758932285439395312934066432926216634873388,265865153628366511802365025487315023427,435152680999474829618877782966077463409541076669131602313011045339416035341937,853412747171025180891181608135540692328596429112950092270703078895104544319337746665823907381489508136642,6991146025554247676597616095583684901366754416531357896753812543816648983681480422316030511671229010749273905,16994218734260126271244128570865535299971299128,6991146025554347837659059989124517360227385783824104485526077326052174168284031452044255934149140078550693761,75761580695978318846479683746132438839931383240722923777485609952955856572217906148247401880194777881734115604356,561535859766862669171943009098101518269098279510281183744466260300042675054125137992171082726740263598116487903164338,412553494449969594825588140942959544810270103099207137313941285738668101842874,110692909229814019612300915661712068518801218334467541011297140247321411511807749845135596203304902789538470295607786598260309369532560137042998688069631]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2394977024066592106831732104227910812441174056920171562160270253262175327632923512098867023887333217601574694400327779937451952558691012339729031348097755390696387843140451303949700837186536839906434078846245285278270733155410072656953122213707956228718592989270344123300768255036562197310580038844088736826333492001466731496005568135936723970057200192718821554428694415889354360340153593062058914908210421456321502176026236869976578532782897826999022956581512905267826156681481465689858366327648307003600769972209704479794143296528798780996940559918921650708702391768398710788662471175643593246215517287119046496259550915116396754296719217535621352264164341508941794980192127450435623314964728888029739505889064359918059184967983761278984187020789064287507468123420433702971290296042884017964195396568080429780245845070210406659346380965065703311478969419090227652900868195390067944197718497315519552713721310313727453018439787983459929137815021335085337385563229027489014399547928529871275309871161106727982239602390235667469252638937386263035962518689614059496560878056637719428649577494857211237480768509688892173311424339383832389382487192889009147463276367347369174948599737964512567978676801061704654860968729092308855634811002298012589453569628067267907677587544393853049633151921663834057858847735186716212530191694058504301103021163412481997871879999011617723894917493636913146570105818426894087330195442767448814135445912885271699635106434660381986763111932647386370840902458364343061335480911176350803914628972594440202862921039155155876785514742385179881822058334452528826038942451282165965150244607521978572035525832391602120589520497202467676306881094321173728195922627566010426959489781753095148951081516491397817614260259517765575703782293315406577368288804205599697930755857008259529885635560681732806702453744768301683017065886585267673049701738505659448592632528576042469509768369851511355108925820482653599801598498237236491976738207758425745121968634576758454269852679959643483656065160424598081268790785936384389174016895733903435730402349073596476904528371422506098290348789181824635958927517379791071737565584182827706219760740773871917415640101728146190766624677825792399383973199193217182399666053782474640461135864541611885662848710142247614214118443643906103141127370725576127663481185716650394844407375203691003036964503446199256411416172798163931537449683258288563059419748014968835814396835478436781633563075507621182781465803898270129249554848000536144855788166394261825635233744853380218273425573003730948359336571373896459651265042160496046067468199650983502674807877330525762174280011211984073134863910152400034080293283643224973833318189603832846968117581969649016433650433511191531039481760081632640467036171002483589573711217884088243492068250134176777202724960975374807139205557684414520695526043422666205305491369520664497635435711246604593792025531165708008)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [32454242386275208690022663064139818,309095714189234268503074090703177208341561759858157686841501044113954516821278567286534825410916582825169699937040739,309095714189234268503074090703177208341561759858157686841501044113954516821278567286534825410916287677264520584214884,309095714189234268503074090703177208341561759858157686841501044113954516821278567286534756082647310237125238709139813,309095714189234268503074090703177208341561759858157686841501044113954516821278567286534825410916287677264520315779430,37731410423490511291879161462790186565132050763935264507019170424066713479159981195890973244083176639896249022823,37731410423490511291879161462790186565132050763935264507019170424066713479159981195871166203454610555497326164328,37731410423490511291879161462790186565132050763935264507019170424066713479159981195950399203738224716660862990697,37731410436933081073727438224584039948574031453065239219432125276376150791690210763668540818315907981660500638058,2373676047435296263217515245866686592250752663379441568350101969605086616528722462625969552916368196331328227391803903807337615440235,12716820539124906019823895000890637898605466300583985700150640807130615947341252865406636778436974,853411379805484573139418353748199224577004796664344697320204043437628902908430068314357577071539825785253,33131631475535303680829806415332070173644896373839065860467259303824603558,2989183884534023868768483016992055674288584,3773544698571522418868818655693,853411379805484573139418353748197788973313222882185516676701059994981577055756113659855582414272393755099,6991146023366529676124532529853939255611713536439922363423412097116805532295921437100693747669739276100286954,195392422171749341779153836250511974741435324907507847005177438158808864799942211348894071800827115371039996470674863461020676854203948317183]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 384125574156254226253709132945238217338851016774213700609706928307774033749790282988275759427089585860144642829862963161634335877989988882636641864357297572254430187449427064904358458127385934567773549497492716024381987792253761891665247251785028176020870000909828705880081073573443763132050887453441882469325914084866031545090334246873879560708533480120873593512633412108689206378539716887513069734607720942311504153791067581417717944781788335413986551711224228387497637567509571917079339681660078199949274738202470585213747748039668062831895954635177140249322311279278256680075440059617631425408288094313327640073439471375032581389289192636906028149558595454975442044730625459580423043149853823699313921336070964226408091595772237931036632064795171280800991442671662840166101262686757437145104827375955211927642940119697124643245396854420031567683554139525242906143233387318831157690613188125142219430714230086890555732838314527756866471721438536680544156862857590068939556669006131355239839220030390270156933386588072704539480903742415017245936007556642209170951958920253061319477093689926473928210476984192131016889930703339845348892238200831061075702079720694776956548863203889266375758100511068839415575082114258395269679790541673959002001261510040599002396689945049088763422412038449213244701321130111725515264903453232900913292009118109481288468671338030509254059875643546972872580324962437008599612868627913475619891408052070227191727007673969894628347718035866037984648402660748958211476416193882814577236322057483092726565736297866242958799738777247757482146096791481178546496869081963200616102142399761820229776934424193014388871331386185044246037181611387735156937813573896756361397204374585753793775776176321611871523188924804208574290199159653865796940887226793227054065131307129996288611831645720587078405745756180532783664675268635781951698732713958156008692514884414037959104907564888850110503450593011906372445882071235258772020110575071007338715220367883742884171020407115987660454533790656265829169374876608880583180595814131844118322663952962503932648269839522638837198870288949852993562585904619446993281846397686042566976600747711097735668873112464255075357304773327228711334772374250334531392844085447266812394660394693506594105261475500885290692549946728829468827389814704902142147499351608874617144505557124755875060238924642548666104689952520191353038431855909917837734593225864307737502711520936372295531108514345571689191292857210869417137325597170465689702805826414388794525188520157533492460562413587160410339575504772181121665333650448728823080549317131330990107514516985181450476868897481738982585868539449137350192066730515468533226535861995661560250052505274447583330248804777111721344413952081975595163761800207676622324039576053163721942295634551588383808900838854506395627458566665262503546492261495409350335240)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [4697647407376758545838782100084282190646783795885420285204131742601641508566378123703645731677368883003636542,271414325047585203735841068908793383462756546821271606826275693505711394274114,8807596927230666313323784366658063819102537293250359390641017388099465752541198700179911951330658302879185733,265862475864986438501787129623377099593,1393964742452891640854550571933619435354956,2482857681396803834233300215789814867573584,4605885061461244054184467952000755195938971040519441468141988577156581235249021142083788965047850488821824376,4605885061461244054184467952000755195938971040519441468141988577156581235249021142074114902123758043424471929,1392043343244452784770316624256926942617121936460000004815817801963038887081911192735746240978529325583799672106855264646907404860318,40988052623969214324616216245358582618245211879024426697627262029590284367330701991508738827738318445102817290900392116337567,20743132872143929406823423320669280630002988677163588580777250502843913747947905571195034025668562240219721247540113091705766,329669314529129430118718044039682735018,1022711928802265480650139772465850081668956753385188312974202411801161866892696418354538331068,1393964741803854533537697172403905852881854,4496487189458531811587967269823,37731410423490511291879161462790186565132050763935264507019170424066713479159981358219583179305460231376939891648,4697647407376458111548786956909552309293131748817649209745069596936426494143543279989096429529995401322675138,566724052806725634188065741836342099251068313790627227444647418928563432852604189300425875642328599870404,135617922992671466966481831261963849484291671265795922581717144408542748247736214875137587911720025029,160190229641663062770522470176761592775,227301004260727476351449732354898765901068815882614493962754834755180703184062610326174664,8378088720287216156929280819792544572025054630113307061442966571506860298120021582749523408698314,981076830176426052481331963332920607825537699097555896997730745484048856285219051937711897008130828123083,539378393857114534685206587795647215551382901032828094474088871716379931499299929131037307781522689894148676591401932,8378056120748158817485944353823078824542935385750302055834788292333988945237670309991935473990605,8378056120748158817485944353661319144540031546982299965312670508292166078702426875105313812495310,65838951565377554288252104558486496103638018872405387116422508795627240696526478513635695277925840829086766840783,65838951576580106188559981897834349347594556000933407430716331938153143909383327589772381203119004785174103833552,7890197480835004839595917132570708802705011824937214814732598644643658431684737721712501975824915257465355217,8378080573138807320611597159735934401912509287197148528921621147475353432939971659403645318970322,8378056120748158817485945016309848276435607060102863789168172835619538840327157888150950127975379,981076830376674837098917283557452236211525336521515468073717379408829254910588937174752911735611700919252,65838951576580106188559981897834349347593341253111766709395132652881769343456966786882941814159320418568504458197,65838951583299887695082868951468062361957407491983971593173858388241447309006990620214646150497974532182751951830,157799368604507385317570958373205001691948167801286733167229531935280803123668116499492211852033104389131617794077367311675173840060132998103,8036981393625501243720700915262976669678139641200551532386541054289641678154396615564614360332749269563980760,1142338451813476740259842388883371971951296173259383639589053411953285243523756177590074777654352106601433,8036981393625501243720700915262976668353004342616763285199067928732452791283783692907900141741544618594515931,75759287197362328841754336932866457548026349374190100587160277487654438053590782593015561569235134015559000243164,780530556071907025060332711313096626665683667129969429186499661319699270883179556458639179013827854423015146963030560525366594892965079161093085,1128899983360422144175306121838595081675692133404430307299523021163620646617083911086523395674729022077918,8378088723272005604195088802140217032012436853472547795856014561799006758037808700800603554692063,981076830176426052481331963332920607677253055512820903444188128712402692443409158775591099176772717100000,65838951576581200281230652072776828644904228365793840617080984766270212168663545739723646251777885555600365042657,981076830376674837098917283557453561495108563894497649100385553369362289365321487051092300771620781407202,9247948663688478044022664645822054393177862800334410929912514244019048319983283350133903420977080224268270563,10128652130040947451041718138737800294887187885207048331796869873657508265815660657467598079811404651191974884,38032207385335369303941545436150985039307162163822879593114299879380021919749876017102720111792272396000419757029,11403619068536718135974409146249496961496443857120720746034290017697388003527236922727525920867755427440032507641265958872777596430564326,1592402132778985186075557654902855519055917130392386537,1148880900271105940378479606765,1142338451546466138553870643904080910056513887874441628754089999320756640282272465688343570275874742844398,34239015205649089571513020943809519,40325154320364856091508314406173680,329669314529129426577015239489002945522,20825795128983469312677086050265459563534485716341268659621036760175923784728436588269060922449625601165775179412711650999283,20446174389671831156207438046706676,74556833394979938611170321101523918729515456980744584233348416084769979187773349016959790507352720026790183156725,7339757812997020545889377305939833854638984052204455731465755845831811690973194050596115899344555000425724918,68633035741168917032844844383513431634026221810857316762218286947500094512258217275158477295512042487,2024938603241144018799440188124428000758665753086336423946949607925880760422772178654123801593,7339757812997320947591273526121954843901507315315483430093791784396497133011251315132704961573333829509725183]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1100505977052584679819307254624599095764953224089910587558501719636794262650741700074711758495204290252765214053038970617399794129358081257568001283739028058486327141385729346676781884717570896523159907189218865448731844933296302096636785908448984166476526501507810323184894808393233144410087637887716847259645311251481919044195035995582310222978758942989252951424442545709126081026229136453220762647290451820533904016748054840163126340329322741648921769685326975913741871649947573979043135873640020834721490183951374743472844356730916870049195620175690199598841789644229839904891741337234758790216143260136684464407649496532811516449039830399946890944820099180815333329618947371633411615362039560826364489459115790624448487388448445057605655006106738583564790698637322573298944055622679489732008800818744308211513845592293537799332313363466251724522313945461560836233290380193018754579535660160021218213557951683725527031248354772655077446320626329891669728207713056700509875857052025234505974407407192841610791257796574963167078558097721651404520002598362396385009797986750855880666381549581089434029179497218577243402838452818357126553410543245112637088082346285481732656089037906598462894435558607766350619122967768849978763307177953853207082601561545979820237606645872830102811168650046158921647835391458182247342222210091470069974937419487781053318013570138216051341649238410756832200126057803676055200152128184756376514509172573387666662829450945360574608332956908471464132327247746559443383669196942154492369666410230058193226364785973778423189825925330993275483762080369742673159288188711661725631420715266347017550557188940407877229519166779874398406034798732214589324450597264419181293090246027318192021847758379203541639550141621887619555337015240316446282296050444172266082849457077526732156006799368880278004298736217179683815647682630812180007358654210632283329664349445316412520206425909946629251303081486805287499096946246850536692242448076651948256643937786423915638518449537134396637305372073698755894350961187362397721460138196970510311062497158202213491817410707804976706952950794157754573657611246629308328441549034812622952091764658258742607353039615849237784355280902574655339608417384905247681462583529075082834759221702870915187913507715709315193473473339990229832609550315320162747472657659559707802221315137450511829262274008792574960858679443282922695130091367124595390635142654608627090449947289041487354975249981602723033220715500410156346558884573331444130576424795867961484217123815969589606793460825332566257062359491479730593212249398602369609159382836529067208669557695174178523972414451914501665515317737367241394408639692406735350169961307849234058871899256889332689650714727308634484818979635936648637989552130253191182708446029349408784621408686159142936777247497964992750306289165195669355358260123452132357923378640752644087449932064896111392538144047383607294465707098156591721152741658314806675135878087763279914758995347607997894775456258489272713239923644450102166318242633037990447927166615012153618235868943553273754789349554262221408844)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [9119512739005316038899374320694253320697118483799041883486124785196063842817858261658450296558012533192113162,4418377247255299931313630281197513888223009094745920280842363790331147561664005965311153672937194770946273885209697041445,2351494689882329739415636919311416979152216444047343459640277223991019056701982748070244449742501843366512166545044721469660296494133,16713943599743635205442305239333942,2057531179348348308292172880183505351491660812011206217059247622149656744126748295902036868151,36195346409515417037321259263570001175270874357470062433863461167852239512988764586911344029091890035035579730297812091518087,148870564044954725255556917209259475623132030364866983304404872822920252604528066925207520448372613331278952129965285264314922061835758845279,72151925790219533218929361126690710205002162927891442640125530072246885627165782483003865198208300367920813423977,5003424392574366982985377959638498854766261215701223962109411674440526470145332777949370433786947910739460716822356147575,591067824484807961719074665067039678424566588216443258883741421667227925810127120826053524631034916051729550432910802,324943386102904991243643881163546533436228478049809454118161743688283746797403188424194701332371170733445541967515541737593486847]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 59787865819844676333125479630000104714906208152462746677654626603529108864412117633562263313275578311244191869257132433370894786198302374736563715621814011915489132867860000037534280355019212599771516595548339827813002238920487653782633787158937346619016125706477613977043918153520045895578093438407366954435684677769615631110656944223087474709121528776927213732515052111479592284053231213023638606373020720584823328224435434669291804642264588169680833922481225579864337411650060290309910933561074405278060496365683854928449410651627032119328832196685236362624670369350759767303753638823561342678488091639400756417683765641229887124583186469204666138416219839729771980586432480261927830798073904230683197541430830853477700416210500079419841074486608690007310973556370368778132401896665306242943137402247826463362596920127740914158654887001098097496017291982642198382828279164771413007264762168499115497758124267776331164095685589436228374152438441918867364214640707500315154828256211740057283313693672214999009799785126997055196964222049224417136609992719248302780215577730546882245833946499096132723506039486299446105541696797298940388914212692599198615370389602763668223565947288681709375993344784788358980392452105751610381006394021143800030629585871954338229441848972294860987849083086579235639365512037499958891057595564957193403048462282944491481467866148216385918541691082680818099505605370506026171884866839589615216327998593720975684101191917452555124770296329122523095093425560881983056230445417585574581336879096734056728598774198794483715895241068785942476921568014955631436934292096346301970644335110605554075146406129284178132778770982424711395322919671055459383670155819365165948969294181401040559274131564097589063448438632409796399366360208534308617676702542110590459411585373344960846834885439729843938859367045639187585713882193757382468160858965310979358885118179405817616545348150574855400555924157114062802298098368302183179458529124024891427466449363221825508650980208131977401393337780742330357985509935577291213634815298562907570339003718667046030987997452999346831538034854070592617566045552455968458727178599503670709540271380553799727306074176479821630727600586651179350627513607937610435203174609989800057876494870904671196840925656878105302680776269482853581680609695838561811616216443373011759504128574531031389714581979668292313028273534353725378450880873584299365308085927332886750092784960760808158039699770605652223887450798970064233685975951847991866887396034048270487925805208239173281282400880115250958683237632844876822518829210891848793888437868306729438770801216751301459377242775916152794611981083910212642290676454394943034691798103308883576516880796056048927267662115309367025347439401945889256832121675462347054273643763949808684335292130665612792495085148524812109162642541005956616905395630455715093352745493031381331786404745203879190190885048)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [20446709151960999489866734108458556,1022711928802265480651023222958185940984388196802574859251746827386744098912329702558794890996,37731410423494065807979417209654830987736971290963853793862726402716001600159018703478269537515749487814037847815,8807596927230666313323784366658063819102469888445771771289185977605741438961664575093441075379156010076847881,3044687836422441466114370625530052525288911934858563129002906657396735138284787336511794731361820967974336053956081204598589737778959,8378056120748158817485941040593873641066512585915910826479442970895877803899492881047317215559513,309096465979766199206072848606780354583324423018750894824091618953861911179635685284214763229923315225600228350607197,8378084646215263487957108282496763612529465991831783524851860467713355048966634901873863910604661,8378056123235685677463820744858685647913823710370166844568222104782888295590002742047176963243955,8378056120748158817485941040593895033630167631971748225934015640821854473385681895379705935282100,8378056120748887370206241371981375707625954804970388364940322379500451053710792234707772097281973,8378056120748158817485941040593873641066512585915910826479442970895877803899493007148106781933559,9270126643702636647305267500936305329539591389731873743424210789529587120705347126724879144956513550664230245464981381102440119713900263898701546893584395913525625854603287296799493538023727645704191]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 46628572733356218230728198515234583219789714413283597616260737420342187860701306191389984771694321483773082860672910579978711384970241950661960905512871062968934908872992040086455991218392992271386140147656606853463894544425634978239455912085360391341706668327644082264484032949604885544842535407677306863109175581988786531449796754619814362423632620941476228926196548074014407271774063887452882362691160565914726115214875506440057796012947441688897058028845613176287280921324525988896307291139556433149896933432307209544501378545138837488521749134174555621450707607786898935452556587505319916679646592683472822304432884818339206695476603641384079569740693635451005840947769451810488757169196465699589304660303935549398058074516853350840617625142664248838201287093417478839632343042892192796143387949294066914027670452945914720323573353498997680140692069610961693229508719017746649531833679354852709259691953286521381018031290218879865156665212961511612836477292996687223383110643425907633692792586323909958882501597251446078063314930891709140768100904187551627480254512220041195077262533830501313077159278783555062158593144447238787947402901588456042319865680226199590156616826474418535822064007992090900242880082720190097212703281798242886326634486981634912423019301798186573480660648704233391004393043909841603274759102814465082940509502062938811874923477807788388792034478505228085245377175012183204913502260882498087485763907977433103635587895796116749498780105257902159528234847100329145186237293741336507070717339309227737132815315814270541298649482036966568008856503889739685709277028178071315687214006939016466858437007235661124108758635799865701365012047431125763684824239529383798896323860605426943689891977419553518838884984209143667953303247511496322904204613649352999626567119904120425474878166985703936616546976131761099209838574061410858254766504263029907004124870790743523269217128414819509255818619990245398883730692531100991478346486454122908819964674904504375841381814219113786688409756733022377084704481578276031698552877460600354204227864702807578359393112398846740410447028978399558971322996626962092770049866822813865631601854546177601946819941730970042995363167571346526577242127063950512088587706815668632839504234054960800167231500445049157012576176027474266136488732181404745243416998655449486630881548562394309050844812365337155035270585511499660688650350148181675348268508968231249836603307481415235621876943647490293082847809466206689351724668482339249184669225457733979076472951021903820769361821620731649786371994302112978621486939440455965365322345930111276627445158922515268825095240752000905735351501568200905333822587861218905819570257289905625751936785496537339999715462426533196136415103132022557317788835659037622276475702622934366352070627132241521442353245189628306957311288617730898577869993800851442225519166996616317588)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [124842764746370297930925205954818034783996829180656534827939316196677214890049753290227844]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 133 s24 16384 (Replay.Compact.unpack 133 16384 237590806128938440187720304295846521811928590785047241261831966976475567503306320546693816741537470824563155486943052490063795165138715026593155935474760859716040910629756544938407211126842718515477610896532379072807520775769173589776938203775512782508445612484530423766848460305624539812779387892574180089063401614007663631233542614097788287864574834109008182681940585639500288876832903071936558991797461539567356793544402240636203998020290743707864671772785440175666895020325040506548969589429217029881958232756426737151396534171118505598980068299872743534355778087434807210373146736388596669599944086737781423989130973562326907406381695832354825533722115951323708408664857806418937988529686909160536720804941599599714894556)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3622036698481894665651782816541283320547533643122789737001636981024550354952 := by
  have h := step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))) 16516
  rw [show get s25 16516 = 3622036698481894665651782816541283320547533643122789737001636981024550354952 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3622036698481894665651782816541283320547533643122789737001636981024550354952)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b13 : f 13 = true)
    (b27 : f 27 = false)
    (b32 : f 32 = true)
    (b38 : f 38 = false)
    (b39 : f 39 = false)
    (b42 : f 42 = true)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b96 : f 96 = true)
    (b102 : f 102 = true)
    (b106 : f 106 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 252 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3622036698481894665651782816541283320547533643122789737001636981024550354952 < 2^252 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 252, (3622036698481894665651782816541283320547533643122789737001636981024550354952 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=27 ∨ z.val=54 ∨ z.val=65 ∨ z.val=76 ∨ z.val=78 ∨ z.val=85 ∨ z.val=96 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=126 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=193 ∨ z.val=205 ∨ z.val=212 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b13,b27,b32,b38,b39,b42,b48,b49,b56,b61,b63,b65,b76,b77,b96,b102,b106,b113,b120,b125] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have incl : ([0, 12, 48, 31, 60] : List Nat) ⊆ u := by
    intro x hx
    have m : x ∈ ([0,12,48,60,31] : List Nat) := (show ([0, 12, 48, 31, 60]:List Nat) ⊆ [0,12,48,60,31] by decide) hx
    have lt : x < 64 := by simp at hx;omega
    exact Carries.port (has x m) lt h
  have full : ∀ x,x ∈ u ↔ x ∈ ([0, 12, 48, 31, 60]:List Nat) := by
    intro x;refine ⟨?_,fun e => incl e⟩
    intro a;by_contra no
    have b := (List.nodup_cons.mpr ⟨no,show ([0, 12, 48, 31, 60]:List Nat).Nodup by decide⟩).length_le_of_subset
      (show x::[0, 12, 48, 31, 60] ⊆ u from fun y hy => by rcases List.mem_cons.mp hy with rfl|m;exact a;exact incl m)
    simp [h.size] at b
  have hp : Physical u t p := ⟨g,h,ne,fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 31, 60] by decide) hx))⟩
  have result := Reuse27.last (total t p u) (Reuse27.link (t:=t) (p:=p) (d:=u) hp
    (fun x hx => incl ((show ([0, 12, 48, 31]:List Nat) ⊆ [0, 12, 48, 31, 60] by decide) hx))
    ⟨60,by decide,incl (by decide),fun x hx => (full x).mp hx⟩)
  have b1 : total t p u 1 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 0) (portPin (p:=p) (d:=u) (t:=t) hp 0 0 (incl (by decide)) (by decide))
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b27 : total t p u 27 = false := by
    have eq : total t p u 27 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b32 : total t p u 32 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 0) (portPin (p:=p) (d:=u) (t:=t) hp 31 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
  have b39 : total t p u 39 = false := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b42 : total t p u 42 = true := by
    have eq : total t p u 42 = true ↔ (∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 41 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 41 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b48 : total t p u 48 = false := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b63 : total t p u 63 = false := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b96 : total t p u 96 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 1) (portPin (p:=p) (d:=u) (t:=t) hp 31 1 (incl (by decide)) (by decide))
  have b102 : total t p u 102 = true := by
    have eq : total t p u 102 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b106 : total t p u 106 = false := by
    have eq : total t p u 106 = true ↔ (∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 41 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 41 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  exact block27 (total t p u) result b1 b8 b13 b27 b32 b38 b39 b42 b48 b49 b56 b61 b63 b65 b76 b77 b96 b102 b106 b113 b120 b125

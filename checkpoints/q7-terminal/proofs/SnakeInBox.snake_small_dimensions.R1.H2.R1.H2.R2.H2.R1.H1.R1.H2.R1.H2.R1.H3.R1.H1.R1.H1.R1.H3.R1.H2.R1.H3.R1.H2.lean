import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 11545476112387)))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 20341837570051)) (.fork (leaf 21441080778755) (leaf 21442020302851))) (.fork (.fork (leaf 39035280089091) (leaf 22541666164743)) (.fork (leaf 40134925950983) (leaf 22541666164741))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 653673446877058986333161201668)) (.fork (leaf 653673446877058986333161201670) (leaf 653673446876986924340606976004))) (.fork (.fork (leaf 57729259741193) (leaf 4227337)) (.fork (leaf 4309257) (leaf 14844279480323)))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 663578176264681548157429039108)) (.fork (leaf 4243725) (leaf 28039358603267))) (.fork (.fork (leaf 64327134912533) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54428711542787))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12, 20, 36, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 29139809902597) (leaf 29140078338053)) (.fork (leaf 25841275035655) (leaf 56627600613383)))) (.fork (.fork (.fork (leaf 92915779313701) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 732891937394506634678946267144) (leaf 4227369))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (leaf 58827026571307))) (.fork (.fork (leaf 94015425191979) (leaf 742816011366238556284191539212)) (.fork (leaf 742816011366238554634722770956) (leaf 742816011366238556284191588364)))) (.fork (.fork (.fork (leaf 742816011366238556284191588388) (leaf 742816009595297080363077369868)) (.fork (leaf 4227373) (leaf 4243757))) (.fork (.fork (leaf 4292909) (leaf 4309293)) (.fork (leaf 747768376060085868192602570766) (leaf 35737416622125))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 53, 85] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 30, 6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 30, 6, 54, 86] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 86] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416622121) (leaf 35737416605737)) (.fork (leaf 757673105447744466510940487698) (leaf 4243763))) (.fork (.fork (leaf 4358451) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4243765)) (.fork (leaf 4276533) (leaf 35737953542185))) (.fork (.fork (leaf 66524816023605) (leaf 66524816023593)) (.fork (leaf 32439015923739) (leaf 67623924949019))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738222026797) (leaf 35738221977645)) (.fork (leaf 68723839311925) (leaf 68723839311917))) (.fork (.fork (leaf 106107234672701) (leaf 106107234672697)) (.fork (leaf 106107234672689) (leaf 106111529656383)))) (.fork (.fork (.fork (leaf 106107234656313) (leaf 106107234656289)) (.fork (leaf 106111529656381) (leaf 106107234623537))) (.fork (.fork (leaf 106107234623521) (leaf 106111529656377)) (.fork (leaf 106107234557985) (leaf 106111529656369))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 64, 96] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 64, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 64, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106111529656353) (leaf 792320313167227029817276104736)) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 46734143692805) (leaf 48933972287557)) (.fork (leaf 47833655336967) (leaf 812149115899509319876720754696)))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4309321)) (.fork (leaf 831958574674898568059919368208) (leaf 4260177))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292945) (leaf 4309329)) (.fork (leaf 63227757764691) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 4243797) (leaf 846815668756377456688769843222)) (.fork (leaf 66528440164439) (leaf 4211031)))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 66526426882121) (leaf 66526426865737))) (.fork (.fork (leaf 66526426865689) (leaf 68725718556701)) (.fork (leaf 4366867) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 65427989127267)) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 66527500509225) (leaf 67627280851043)))) (.fork (.fork (.fork (leaf 59930565173291) (leaf 67627146567723)) (.fork (leaf 68726792478765) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 4309357) (leaf 4334095)) (.fork (leaf 67627952005219) (leaf 67627683438643))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159701)) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 66528440377431) (leaf 931005867666333555936184696888)))) (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (leaf 4276601))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 68727732019293) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4292989)))) (.fork (.fork (.fork (leaf 4325757) (leaf 4235779)) (.fork (leaf 70926889590849) (leaf 74225961426947))) (.fork (.fork (leaf 107211444477955) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4571523)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 960700713901814876047806603268))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 98] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473221) (leaf 78624276406403)) (.fork (leaf 83022322917507) (leaf 83022725570691))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (leaf 92919001325703))) (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 84122371432581) (leaf 92918464454789))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (.fork (leaf 119310501748873) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (leaf 95118293082253))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 980510172677204124230803816460) (leaf 980500500680297353643172069388))) (.fork (.fork (leaf 114912723607693) (leaf 4424077)) (.fork (leaf 4489613) (leaf 87420906365063)))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 4407695) (leaf 4456847))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 66, 78, 86, 102, 6] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 86, 6] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [70, 72, 102, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489615) (leaf 4505999)) (.fork (leaf 4538767) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))) (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (leaf 4456849))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (.fork (leaf 99516071190661) (leaf 1000319631452557347465475424276)) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441272983) (leaf 4407703)) (.fork (leaf 4522391) (leaf 84122774184073))) (.fork (.fork (leaf 119307280507029) (leaf 119307280507017)) (.fork (leaf 119307280490633) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4473241))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 87421711769627)) (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (.fork (leaf 103914386186381) (leaf 1020129090227928585098253926428)) (.fork (leaf 4522397) (leaf 87421577519247))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 94] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 94] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 4407711) (leaf 106113677910169)) (.fork (leaf 106113677910161) (leaf 123708011454623)))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 123708011454621) (leaf 106113677861009))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 124805644050563) (leaf 124805778268291))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 99517145063557) (leaf 1039938548413040041170150916132)) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (.fork (leaf 4506021) (leaf 4555173)) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 1044890913106887354177939357734) (leaf 1044890912811712427400822308902))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 90, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 86, 90, 66, 114, 18] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4506023)) (.fork (leaf 4555175) (leaf 128104447402121))) (.fork (.fork (leaf 92919806631977) (leaf 128104447156265)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (leaf 4473257))) (.fork (.fork (leaf 4555177) (leaf 1054795642494563965795006758954)) (.fork (leaf 1054795642494554958595752017962) (leaf 4407723))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [86, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555179) (leaf 130303739076749)) (.fork (leaf 95118829920301) (leaf 103915459813421))) (.fork (.fork (leaf 1059748007188411278802929418284) (leaf 1059748007188411278803332268172)) (.fork (leaf 4440493) (leaf 131404458746027)))) (.fork (.fork (.fork (leaf 131403384938639) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865968686) (leaf 4456879))) (.fork (.fork (leaf 4555183) (leaf 106114751783081)) (.fork (leaf 106114751783057) (leaf 132504104607919))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 94, 70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 84, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 106114751733905))) (.fork (.fork (leaf 132504104607913) (leaf 132504104607889)) (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506)))) (.fork (.fork (.fork (leaf 1074605100974796305447552958514) (leaf 4407731)) (.fork (leaf 4522419) (leaf 103915996995749))) (.fork (.fork (leaf 103915996995733) (leaf 99517816152213)) (.fork (leaf 103915996881045) (.fork (leaf 134702322458773) (leaf 1079557465668652625654730358836)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [84, 96, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [84, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [96, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [94, 82, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 4440501) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 4407735) (leaf 4456887))) (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288719513) (leaf 106115288703145))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 103916399648923) (leaf 105015911211163))) (.fork (.fork (leaf 106115557187765) (leaf 106115557187757)) (.fork (leaf 139101174472891) (leaf 106115557138605)))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (.fork (leaf 139101174472861) (leaf 1099366924185760434108920725564)) (.fork (leaf 4440509) (leaf 106115691405495))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 78, 126] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86, 78, 126, 30] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115691405487) (leaf 140200686117051)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (.fork (leaf 106115691421761) (leaf 106115691192385)) (.fork (leaf 141300197744705) (leaf 106115557171265))) (.fork (.fork (leaf 106115288539201) (leaf 141300197695553)) (.fork (leaf 106114751668289) (leaf 141300197630017))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 128, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 128, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [88, 80, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [88, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141300197498945) (leaf 1109271653573455062324326301856)) (.fork (leaf 4424129) (leaf 4522433))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 112713432342661)) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 1119166712108040133912984830020) (leaf 4424133)) (.fork (leaf 4440517) (leaf 4506053))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538821) (leaf 4587973)) (.fork (leaf 113812943986823) (leaf 118210990497927))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076801860423673539772486)) (.fork (leaf 119311441666247) (leaf 4407751)))) (.fork (.fork (.fork (leaf 4473287) (leaf 4506055)) (.fork (leaf 4538823) (leaf 4587975))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279361364104) (leaf 4424137)) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4538825) (leaf 130306960629963)) (.fork (leaf 130306960629957) (leaf 130305886822541)))) (.fork (.fork (.fork (leaf 130306960629901) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 123709890896077) (leaf 132507057660109)) (.fork (leaf 4424141) (leaf 4440525))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 68] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 70] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 118, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131406606491851) (leaf 131405532684431)) (.fork (leaf 131406606491791) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 4456911)) (.fork (leaf 123709085573325) (leaf 132505178595533)))) (.fork (.fork (.fork (leaf 123709085573321) (leaf 132505178595529)) (.fork (leaf 114912858284177) (leaf 132506252353743))) (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 123709085556937) (leaf 132505178579145))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681)))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 123710025179351)) (.fork (leaf 123709622509769) (leaf 123709622509721))) (.fork (.fork (leaf 119311441666201) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 1168690358751333830316596461656) (leaf 4424153)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122610379350171) (leaf 122610245001371)) (.fork (leaf 138003676356763) (leaf 123709890977997))) (.fork (.fork (leaf 139103322218715) (leaf 139103053766861)) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (.fork (leaf 123709890863197) (leaf 139103322218653)) (.fork (leaf 139103053652125) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4587997) (leaf 123710025195727))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025162959)) (.fork (leaf 140202833862871) (leaf 140202833862863))) (.fork (.fork (leaf 140202833862815) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (leaf 4538849))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 129207986053219) (leaf 133606032564323))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (.fork (leaf 4588003) (leaf 130307766132963)) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192165) (leaf 125909316706469))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 98, 82] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 128108608643271)) (.fork (leaf 128108608643239) (leaf 131407143526599))) (.fork (.fork (leaf 131407143526567) (leaf 132506789404873)) (.fork (leaf 132506789404841) (leaf 132506789388489)))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 132506789159081)) (.fork (leaf 1208304440340565946931072008296) (leaf 4424169))) (.fork (.fork (leaf 4473321) (leaf 4555241)) (.fork (leaf 4588009) (leaf 131407546245347))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 119, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 131407411962059) (leaf 131407411962027))) (.fork (.fork (leaf 139104396091627) (leaf 132507057873101)) (.fork (leaf 132507057823949) (leaf 139104396091597)))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 132507057627245) (leaf 139104127393965))) (.fork (.fork (leaf 1218209169728260570747894071404) (leaf 4440557)) (.fork (leaf 4489709) (leaf 140203907735787))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 118 [117, 114, 126, 102, 86, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507192090831) (leaf 140203907735783)) (.fork (leaf 132507192058063) (leaf 140203907735759))) (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 132507192107241) (leaf 1228113899115946189564484649072)))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 138005152948451))) (.fork (.fork (leaf 134706483716275) (leaf 139104664576181)) (.fork (leaf 139104664461493) (leaf 1238015001726190974494014079092)))) (.fork (.fork (.fork (leaf 4440565) (leaf 140204310421687)) (.fork (leaf 140204310323383) (leaf 4497955))) (.fork (.fork (leaf 140204713140467) (leaf 140204713140459)) (.fork (leaf 140204713140443) (leaf 140204713140411))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204713140347) (leaf 139105067229307)) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 140204578857083) (leaf 140204578791643)))) (.fork (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (leaf 140204578398331))) (.fork (.fork (leaf 138005018271867) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 94] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 140204578889951)) (.fork (leaf 140204578824415) (leaf 140204578693311))) (.fork (.fork (leaf 140204310388959) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)))) (.fork (.fork (.fork (leaf 4432411) (leaf 4456959)) (.fork (leaf 4555263) (leaf 141304359002305))) (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224686273) (leaf 141304224555201))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (.fork (leaf 1253401) (leaf 1286173)) (.fork (leaf 1302559) (leaf 1318945))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1433647) (leaf 1466419))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 11 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 22 (by decide)),(Wedge.Fifth.gone h fit 24 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 1515577)) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1712209) (leaf 1761367)))) (.fork (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1908841) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2039929))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 25 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 42 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 95119097569321)) (.fork (leaf 138000051691561) (leaf 95119231787051))) (.fork (.fork (leaf 138002199175241) (leaf 9664815120)) (.fork (leaf 11275427880) (leaf 12080734260)))) (.fork (.fork (.fork (leaf 12214951990) (leaf 13422911560)) (.fork (leaf 13690830859) (leaf 13825064971))) (.fork (.fork (leaf 15033524320) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 9866182672))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(uniqueC h sub rfl (by decide) 19 21 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 19 60 (by decide)),(uniqueC h sub rfl (by decide) 20 21 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 35 60 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩,⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 47 0 (by decide)),(jointC h 4 0 62 0 (by decide))⟩,⟨(jointC h 4 1 62 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 94567664025616) (leaf 98965710602256))) (.fork (.fork (leaf 100065222246416) (leaf 9664225296)) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 123154966773776) (leaf 138548129792016))) (.fork (.fork (leaf 139647641436176) (leaf 11275493416)) (.fork (leaf 11543928876) (leaf 12080799796))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 19 0 (by decide))⟩,⟨(jointC h 7 0 21 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩,⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 47 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 62 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩,⟨(jointC h 8 1 21 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 13422977096)) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (.fork (leaf 15033589856) (leaf 16912449555)) (.fork (leaf 16912638076) (leaf 17046683667)))) (.fork (.fork (.fork (leaf 17046855806) (leaf 11275624488)) (.fork (leaf 12080930868) (leaf 12215148598))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (leaf 13825761358))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 35 0 (by decide))⟩,⟨(jointC h 8 0 37 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 47 0 (by decide)),(jointC h 8 0 61 0 (by decide))⟩,⟨(jointC h 8 1 61 0 (by decide)),(jointC h 8 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 62 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 35 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩,⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 15033720928)) (.fork (leaf 16912769148) (leaf 17046683683))) (.fork (.fork (leaf 17046986878) (leaf 94569274638376)) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (leaf 112161460944936))) (.fork (.fork (leaf 113260972589096) (leaf 117659019165736)) (.fork (leaf 123156577386536) (leaf 138549740404776))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 42 0 (by decide)),(jointC h 16 1 47 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),(jointC h 16 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 62 0 (by decide)),(jointC h 19 0 21 0 (by decide))⟩,⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩,⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩,⟨(jointC h 19 0 47 0 (by decide)),(jointC h 19 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139649252048936) (leaf 98967589650476)) (.fork (leaf 100067101294636) (leaf 109962706092076))) (.fork (.fork (leaf 112161729380396) (leaf 113261241024556)) (.fork (leaf 117659287601196) (leaf 123156845821996)))) (.fork (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (.fork (leaf 13087653934) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 123156980039726) (leaf 138550143057966)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 62 0 (by decide)),(jointC h 21 0 25 0 (by decide))⟩,⟨(jointC h 21 0 26 0 (by decide)),(jointC h 21 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 21 0 37 0 (by decide)),(jointC h 21 0 38 0 (by decide))⟩,⟨(jointC h 21 0 42 0 (by decide)),(jointC h 21 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 21 0 61 0 (by decide)),(jointC h 21 0 62 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 37 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 47 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139649654702126) (leaf 100067638165556)) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 117659824472116) (leaf 123157382692916)))) (.fork (.fork (.fork (leaf 139650057355316) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 117659958689846) (leaf 123157516910646))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 62 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 37 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 25 0 62 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩,⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138550679928886) (leaf 139650191573046)) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (.fork (leaf 16913031292) (leaf 17046683715)) (.fork (leaf 17047249022) (leaf 112163608428616))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 61 0 (by decide)),(jointC h 26 0 62 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 1 42 0 (by decide))⟩,⟨(jointC h 32 0 47 0 (by decide)),(jointC h 32 1 47 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 61 0 (by decide)),(jointC h 32 0 62 0 (by decide))⟩,⟨(jointC h 32 1 62 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117661166649416) (leaf 123158724870216)) (.fork (leaf 138551887888456) (leaf 139651399532616))) (.fork (.fork (leaf 113263388508236) (leaf 117661435084876)) (.fork (leaf 123158993305676) (leaf 138552156323916)))) (.fork (.fork (.fork (leaf 139651667968076) (leaf 117661569302606)) (.fork (leaf 123159127523406) (leaf 138552290541646))) (.fork (.fork (leaf 139651802185806) (leaf 123159664394326)) (.fork (leaf 138552827412566) (leaf 139652339056726))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 47 0 (by decide))⟩,⟨(jointC h 35 0 61 0 (by decide)),(jointC h 35 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩,⟨(jointC h 37 0 47 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 37 0 62 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩,⟨(jointC h 38 0 47 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 62 0 (by decide)),(jointC h 42 0 47 0 (by decide))⟩,⟨(jointC h 42 0 61 0 (by decide)),(jointC h 42 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 139654889193596) (leaf 2433163))) (.fork (.fork (leaf 2465803) (leaf 3088395)) (.fork (leaf 3121163) (leaf 3121291)))) (.fork (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3481739) (leaf 3596427))) (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3776651) (leaf 3793035))))) :=
  ⟨⟨⟨⟨(jointC h 47 0 61 0 (by decide)),(jointC h 47 0 62 0 (by decide))⟩,⟨(jointC h 61 0 62 0 (by decide)),(endpointC h 4 1 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940491) (leaf 4071435)) (.fork (leaf 4071563) (leaf 4186251))) (.fork (.fork (leaf 19932512272) (leaf 25301221392)) (.fork (leaf 25569656848) (leaf 26911834128)))) (.fork (.fork (.fork (leaf 27448705040) (leaf 28522446864)) (.fork (leaf 29461970960) (leaf 30133059600))) (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 3088403) (leaf 3088531))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 62 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩,⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩,⟨(endpointC h 7 0 26 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 8 0 59 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3121171) (leaf 3121299)) (.fork (leaf 3285139) (leaf 3350675))) (.fork (.fork (leaf 3481747) (leaf 3580051)) (.fork (leaf 3596435) (leaf 3678355)))) (.fork (.fork (.fork (leaf 3940499) (leaf 4071571)) (.fork (leaf 4169875) (leaf 2433059))) (.fork (.fork (leaf 2433187) (leaf 2465827)) (.fork (leaf 3088419) (leaf 3088547))))) :=
  ⟨⟨⟨⟨(endpointC h 8 0 61 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩,⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩,⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 8 1 61 1 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 19 0 (by decide)),(endpointC h 16 0 21 0 (by decide))⟩,⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3121187) (leaf 3121315)) (.fork (leaf 3285155) (leaf 3350691))) (.fork (.fork (leaf 3481763) (leaf 3580067)) (.fork (leaf 3596451) (leaf 3678371)))) (.fork (.fork (.fork (leaf 3743907) (leaf 3776675)) (.fork (leaf 3793059) (leaf 3940515))) (.fork (.fork (leaf 4071587) (leaf 4186275)) (.fork (leaf 25301418024) (leaf 25569853480))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 1 61 0 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 1 26 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩,⟨(endpointC h 16 1 38 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 62 1 (by decide))⟩,⟨(endpointC h 19 0 59 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912030760) (leaf 27448901672)) (.fork (leaf 29462167592) (leaf 30133256232))) (.fork (.fork (leaf 32280739880) (leaf 33354481704)) (.fork (leaf 34294005800) (leaf 25301450796)))) (.fork (.fork (.fork (leaf 32280772652) (leaf 33354514476)) (.fork (leaf 34159820844) (leaf 34294038572))) (.fork (.fork (leaf 19932758062) (leaf 25301467182)) (.fork (leaf 25569902638) (.fork (leaf 26912079918) (leaf 27448950830)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 11 1 (by decide))⟩,⟨(endpointC h 19 0 26 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩,⟨(endpointC h 19 0 62 1 (by decide)),(endpointC h 21 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 21 0 47 1 (by decide)),(endpointC h 21 0 55 1 (by decide))⟩,⟨(endpointC h 21 0 61 1 (by decide)),(endpointC h 21 0 62 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩,⟨(endpointC h 22 0 61 0 (by decide)),⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 11 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29462216750) (leaf 30133305390)) (.fork (leaf 32280789038) (leaf 33354530862))) (.fork (.fork (leaf 19932807220) (leaf 25301516340)) (.fork (leaf 25569951796) (leaf 26912129076)))) (.fork (.fork (.fork (leaf 30670225460) (leaf 32280838196)) (.fork (leaf 33354580020) (leaf 19932823606))) (.fork (.fork (leaf 20201259062) (leaf 25301532726)) (.fork (leaf 25569968182) (leaf 26912145462))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 26 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩,⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 21 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩,⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 27449016374) (leaf 28522758198)) (.fork (leaf 30133370934) (leaf 30670241846))) (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 34159902774) (leaf 34294120502)))) (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2465859) (leaf 2482371))) (.fork (.fork (leaf 2695235) (leaf 3088451)) (.fork (leaf 3088579) (leaf 3121219))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 11 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 26 0 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 21 0 (by decide)),(endpointC h 32 1 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 1 59 0 (by decide)),(endpointC h 32 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3121347) (leaf 3285059)) (.fork (leaf 3285187) (leaf 3350595))) (.fork (.fork (leaf 3350723) (leaf 3481795)) (.fork (leaf 3596483) (leaf 3678403)))) (.fork (.fork (.fork (leaf 3743939) (leaf 3776707)) (.fork (leaf 3793091) (leaf 3940419))) (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (leaf 4186307))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 1 26 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 1 38 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19932971080) (leaf 25301680200)) (.fork (leaf 25570115656) (leaf 26912292936))) (.fork (.fork (leaf 27449163848) (leaf 29462429768)) (.fork (leaf 30133518408) (leaf 32281002056)))) (.fork (.fork (.fork (leaf 33354743880) (leaf 34294267976)) (.fork (leaf 19933003852) (leaf 20201439308))) (.fork (.fork (leaf 20335657036) (leaf 20738310220)) (.fork (leaf 25301712972) (.fork (leaf 25570148428) (leaf 26912325708)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩,⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 11 1 (by decide)),(endpointC h 35 0 26 1 (by decide))⟩,⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 62 1 (by decide))⟩,⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 21 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 25 0 (by decide))⟩,⟨(endpointC h 37 0 59 0 (by decide)),⟨(endpointC h 37 0 61 0 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 27449196620) (leaf 28522938444)) (.fork (leaf 29328244812) (leaf 29462462540))) (.fork (.fork (leaf 30133551180) (leaf 32281034828)) (.fork (leaf 33354776652) (leaf 34294300748)))) (.fork (.fork (.fork (leaf 19933020238) (leaf 25301729358)) (.fork (leaf 25570164814) (leaf 26912342094))) (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 34160099406) (leaf 19933085782))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 11 1 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩,⟨(endpointC h 37 0 25 1 (by decide)),(endpointC h 37 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 47 1 (by decide))⟩,⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 37 0 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩,⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301794902) (leaf 25570230358)) (.fork (leaf 27449278550) (leaf 30938939478))) (.fork (.fork (leaf 32281116758) (leaf 33354858582)) (.fork (leaf 34160164950) (leaf 34294382678)))) (.fork (.fork (.fork (leaf 19933167712) (leaf 20201603168)) (.fork (leaf 20738474080) (leaf 25301876832))) (.fork (.fork (leaf 25570312288) (leaf 26912489568)) (.fork (leaf 27449360480) (leaf 28523102304))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 59 0 (by decide)),(endpointC h 42 0 61 0 (by decide))⟩,⟨(endpointC h 42 0 11 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 47 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩,⟨(endpointC h 42 0 61 1 (by decide)),(endpointC h 42 0 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 47 0 19 0 (by decide)),(endpointC h 47 0 21 0 (by decide))⟩,⟨(endpointC h 47 0 25 0 (by decide)),(endpointC h 47 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 61 0 (by decide)),(endpointC h 47 0 7 1 (by decide))⟩,⟨(endpointC h 47 0 11 1 (by decide)),(endpointC h 47 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29462626400) (leaf 30133715040)) (.fork (leaf 30670585952) (leaf 33354940512))) (.fork (.fork (leaf 34160246880) (leaf 19933397116)) (.fork (leaf 22080880764) (leaf 25570541692)))) (.fork (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28925984892) (leaf 31073468540))) (.fork (.fork (leaf 32281428092) (leaf 33355169916)) (.fork (leaf 34294694012) (leaf 19933413502))))) :=
  ⟨⟨⟨⟨(endpointC h 47 0 26 1 (by decide)),(endpointC h 47 0 31 1 (by decide))⟩,⟨(endpointC h 47 0 35 1 (by decide)),(endpointC h 47 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 61 1 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩,⟨(endpointC h 61 0 35 0 (by decide)),(endpointC h 61 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩,⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩,⟨(endpointC h 61 0 62 1 (by decide)),(endpointC h 62 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20201848958) (leaf 20336066686)) (.fork (leaf 20738719870) (leaf 21544026238))) (.fork (.fork (leaf 25302122622) (leaf 25570558078)) (.fork (leaf 26912735358) (leaf 27449606270)))) (.fork (.fork (.fork (leaf 28523348094) (leaf 28791783550)) (.fork (leaf 29462872190) (leaf 30133960830))) (.fork (.fork (leaf 30670831742) (leaf 30939267198)) (.fork (leaf 32281444478) (.fork (leaf 33355186302) (leaf 34160492670)))))) :=
  ⟨⟨⟨⟨(endpointC h 62 0 21 0 (by decide)),(endpointC h 62 0 22 0 (by decide))⟩,⟨(endpointC h 62 0 25 0 (by decide)),(endpointC h 62 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 59 0 (by decide)),(endpointC h 62 0 61 0 (by decide))⟩,⟨(endpointC h 62 0 7 1 (by decide)),(endpointC h 62 0 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 19 1 (by decide)),(endpointC h 62 0 21 1 (by decide))⟩,⟨(endpointC h 62 0 26 1 (by decide)),(endpointC h 62 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 35 1 (by decide)),(endpointC h 62 0 37 1 (by decide))⟩,⟨(endpointC h 62 0 47 1 (by decide)),⟨(endpointC h 62 0 55 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 11545476112387)))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 20341837570051)) (.fork (leaf 21441080778755) (leaf 21442020302851))) (.fork (.fork (leaf 39035280089091) (leaf 22541666164743)) (.fork (leaf 40134925950983) (leaf 22541666164741))))) (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 653673446877058986333161201668)) (.fork (leaf 653673446877058986333161201670) (leaf 653673446876986924340606976004))) (.fork (.fork (leaf 57729259741193) (leaf 4227337)) (.fork (leaf 4309257) (leaf 14844279480323)))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 663578176264681548157429039108)) (.fork (leaf 4243725) (leaf 28039358603267))) (.fork (.fork (leaf 64327134912533) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54428711542787)))))) (.fork (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 29139809902597) (leaf 29140078338053)) (.fork (leaf 25841275035655) (leaf 56627600613383)))) (.fork (.fork (.fork (leaf 92915779313701) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 732891937394506634678946267144) (leaf 4227369))))) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (leaf 58827026571307))) (.fork (.fork (leaf 94015425191979) (leaf 742816011366238556284191539212)) (.fork (leaf 742816011366238554634722770956) (leaf 742816011366238556284191588364)))) (.fork (.fork (.fork (leaf 742816011366238556284191588388) (leaf 742816009595297080363077369868)) (.fork (leaf 4227373) (leaf 4243757))) (.fork (.fork (leaf 4292909) (leaf 4309293)) (.fork (leaf 747768376060085868192602570766) (leaf 35737416622125))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737416622121) (leaf 35737416605737)) (.fork (leaf 757673105447744466510940487698) (leaf 4243763))) (.fork (.fork (leaf 4358451) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4243765)) (.fork (leaf 4276533) (leaf 35737953542185))) (.fork (.fork (leaf 66524816023605) (leaf 66524816023593)) (.fork (leaf 32439015923739) (leaf 67623924949019))))) (.fork (.fork (.fork (.fork (leaf 35738222026797) (leaf 35738221977645)) (.fork (leaf 68723839311925) (leaf 68723839311917))) (.fork (.fork (leaf 106107234672701) (leaf 106107234672697)) (.fork (leaf 106107234672689) (leaf 106111529656383)))) (.fork (.fork (.fork (leaf 106107234656313) (leaf 106107234656289)) (.fork (leaf 106111529656381) (leaf 106107234623537))) (.fork (.fork (leaf 106107234623521) (leaf 106111529656377)) (.fork (leaf 106107234557985) (leaf 106111529656369)))))) (.fork (.fork (.fork (.fork (.fork (leaf 106111529656353) (leaf 792320313167227029817276104736)) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 46734143692805) (leaf 48933972287557)) (.fork (leaf 47833655336967) (leaf 812149115899509319876720754696)))) (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4309321)) (.fork (leaf 831958574674898568059919368208) (leaf 4260177))))) (.fork (.fork (.fork (.fork (leaf 4292945) (leaf 4309329)) (.fork (leaf 63227757764691) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 4243797) (leaf 846815668756377456688769843222)) (.fork (leaf 66528440164439) (leaf 4211031)))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 66526426882121) (leaf 66526426865737))) (.fork (.fork (leaf 66526426865689) (leaf 68725718556701)) (.fork (leaf 4366867) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 65427989127267)) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 66527500509225) (leaf 67627280851043)))) (.fork (.fork (.fork (leaf 59930565173291) (leaf 67627146567723)) (.fork (leaf 68726792478765) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 4309357) (leaf 4334095)) (.fork (leaf 67627952005219) (leaf 67627683438643))))) (.fork (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159701)) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 66528440377431) (leaf 931005867666333555936184696888)))) (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (leaf 4276601)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 68727732019293) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4268551) (leaf 4292989)))) (.fork (.fork (.fork (leaf 4325757) (leaf 4235779)) (.fork (leaf 70926889590849) (leaf 74225961426947))) (.fork (.fork (leaf 107211444477955) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4571523)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 960700713901814876047806603268))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473221) (leaf 78624276406403)) (.fork (leaf 83022322917507) (leaf 83022725570691))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (leaf 92919001325703))) (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (.fork (leaf 119310501748873) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (leaf 95118293082253)))))) (.fork (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 980510172677204124230803816460) (leaf 980500500680297353643172069388))) (.fork (.fork (leaf 114912723607693) (leaf 4424077)) (.fork (leaf 4489613) (leaf 87420906365063)))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (.fork (leaf 4489615) (leaf 4505999)) (.fork (leaf 4538767) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))) (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (leaf 4456849))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (.fork (leaf 99516071190661) (leaf 1000319631452557347465475424276)) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878))))) (.fork (.fork (.fork (.fork (leaf 119311441272983) (leaf 4407703)) (.fork (leaf 4522391) (leaf 84122774184073))) (.fork (.fork (leaf 119307280507029) (leaf 119307280507017)) (.fork (leaf 119307280490633) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4473241)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 87421711769627)) (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (.fork (leaf 103914386186381) (leaf 1020129090227928585098253926428)) (.fork (leaf 4522397) (leaf 87421577519247))))) (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 4407711) (leaf 106113677910169)) (.fork (leaf 106113677910161) (leaf 123708011454623)))) (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 123708011454621) (leaf 106113677861009))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 124805644050563) (leaf 124805778268291))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 99517145063557) (leaf 1039938548413040041170150916132)) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (.fork (leaf 4506021) (leaf 4555173)) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 1044890913106887354177939357734) (leaf 1044890912811712427400822308902))))) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4506023)) (.fork (leaf 4555175) (leaf 128104447402121))) (.fork (.fork (leaf 92919806631977) (leaf 128104447156265)) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (leaf 4473257))) (.fork (.fork (leaf 4555177) (leaf 1054795642494563965795006758954)) (.fork (leaf 1054795642494554958595752017962) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555179) (leaf 130303739076749)) (.fork (leaf 95118829920301) (leaf 103915459813421))) (.fork (.fork (leaf 1059748007188411278802929418284) (leaf 1059748007188411278803332268172)) (.fork (leaf 4440493) (leaf 131404458746027)))) (.fork (.fork (.fork (leaf 131403384938639) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865968686) (leaf 4456879))) (.fork (.fork (leaf 4555183) (leaf 106114751783081)) (.fork (leaf 106114751783057) (leaf 132504104607919))))) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 106114751733905))) (.fork (.fork (leaf 132504104607913) (leaf 132504104607889)) (.fork (leaf 133602945179827) (leaf 1074605100974805312646807699506)))) (.fork (.fork (.fork (leaf 1074605100974796305447552958514) (leaf 4407731)) (.fork (leaf 4522419) (leaf 103915996995749))) (.fork (.fork (leaf 103915996995733) (leaf 99517816152213)) (.fork (leaf 103915996881045) (.fork (leaf 134702322458773) (leaf 1079557465668652625654730358836))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 4440501) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 1084492905179650891422031331382)) (.fork (leaf 4407735) (leaf 4456887))) (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288719513) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 103916399648923) (leaf 105015911211163))) (.fork (.fork (leaf 106115557187765) (leaf 106115557187757)) (.fork (leaf 139101174472891) (leaf 106115557138605)))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (.fork (leaf 139101174472861) (leaf 1099366924185760434108920725564)) (.fork (leaf 4440509) (leaf 106115691405495)))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691405487) (leaf 140200686117051)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (.fork (leaf 106115691421761) (leaf 106115691192385)) (.fork (leaf 141300197744705) (leaf 106115557171265))) (.fork (.fork (leaf 106115288539201) (leaf 141300197695553)) (.fork (leaf 106114751668289) (leaf 141300197630017))))) (.fork (.fork (.fork (.fork (leaf 141300197498945) (leaf 1109271653573455062324326301856)) (.fork (leaf 4424129) (leaf 4522433))) (.fork (.fork (leaf 4555201) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 112713432342661)) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 1119166712108040133912984830020) (leaf 4424133)) (.fork (leaf 4440517) (leaf 4506053))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538821) (leaf 4587973)) (.fork (leaf 113812943986823) (leaf 118210990497927))) (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076801860423673539772486)) (.fork (leaf 119311441666247) (leaf 4407751)))) (.fork (.fork (.fork (leaf 4473287) (leaf 4506055)) (.fork (leaf 4538823) (leaf 4587975))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279361364104) (leaf 4424137)) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4538825) (leaf 130306960629963)) (.fork (leaf 130306960629957) (leaf 130305886822541)))) (.fork (.fork (.fork (leaf 130306960629901) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 123709890896077) (leaf 132507057660109)) (.fork (leaf 4424141) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (.fork (leaf 131406606491851) (leaf 131405532684431)) (.fork (leaf 131406606491791) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 4456911)) (.fork (leaf 123709085573325) (leaf 132505178595533)))) (.fork (.fork (.fork (leaf 123709085573321) (leaf 132505178595529)) (.fork (leaf 114912858284177) (leaf 132506252353743))) (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 123709085556937) (leaf 132505178579145))))) (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681)))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 123710025179351)) (.fork (leaf 123709622509769) (leaf 123709622509721))) (.fork (.fork (leaf 119311441666201) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 1168690358751333830316596461656) (leaf 4424153))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122610379350171) (leaf 122610245001371)) (.fork (leaf 138003676356763) (leaf 123709890977997))) (.fork (.fork (leaf 139103322218715) (leaf 139103053766861)) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (.fork (leaf 123709890863197) (leaf 139103322218653)) (.fork (leaf 139103053652125) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4587997) (leaf 123710025195727))))) (.fork (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025162959)) (.fork (leaf 140202833862871) (leaf 140202833862863))) (.fork (.fork (leaf 140202833862815) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)))) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (leaf 4538849)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 129207986053219) (leaf 133606032564323))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (.fork (leaf 4588003) (leaf 130307766132963)) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192165) (leaf 125909316706469))))) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 128108608643271)) (.fork (leaf 128108608643239) (leaf 131407143526599))) (.fork (.fork (leaf 131407143526567) (leaf 132506789404873)) (.fork (leaf 132506789404841) (leaf 132506789388489)))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 132506789159081)) (.fork (leaf 1208304440340565946931072008296) (leaf 4424169))) (.fork (.fork (leaf 4473321) (leaf 4555241)) (.fork (leaf 4588009) (leaf 131407546245347))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 131407411962059) (leaf 131407411962027))) (.fork (.fork (leaf 139104396091627) (leaf 132507057873101)) (.fork (leaf 132507057823949) (leaf 139104396091597)))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 132507057627245) (leaf 139104127393965))) (.fork (.fork (leaf 1218209169728260570747894071404) (leaf 4440557)) (.fork (leaf 4489709) (leaf 140203907735787))))) (.fork (.fork (.fork (.fork (leaf 132507192090831) (leaf 140203907735783)) (.fork (leaf 132507192058063) (leaf 140203907735759))) (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 132507192107241) (leaf 1228113899115946189564484649072)))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 138005152948451))) (.fork (.fork (leaf 134706483716275) (leaf 139104664576181)) (.fork (leaf 139104664461493) (leaf 1238015001726190974494014079092)))) (.fork (.fork (.fork (leaf 4440565) (leaf 140204310421687)) (.fork (leaf 140204310323383) (leaf 4497955))) (.fork (.fork (leaf 140204713140467) (leaf 140204713140459)) (.fork (leaf 140204713140443) (leaf 140204713140411))))) (.fork (.fork (.fork (.fork (leaf 140204713140347) (leaf 139105067229307)) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 140204578857083) (leaf 140204578791643)))) (.fork (.fork (.fork (leaf 140204578791611) (leaf 140204578791547)) (.fork (leaf 140204578660475) (leaf 140204578398331))) (.fork (.fork (leaf 138005018271867) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 140204578889951)) (.fork (leaf 140204578824415) (leaf 140204578693311))) (.fork (.fork (leaf 140204310388959) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (leaf 4407807)))) (.fork (.fork (.fork (leaf 4432411) (leaf 4456959)) (.fork (leaf 4555263) (leaf 141304359002305))) (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224686273) (leaf 141304224555201))))) (.fork (.fork (.fork (.fork (leaf 141303419248833) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (.fork (leaf 1253401) (leaf 1286173)) (.fork (leaf 1302559) (leaf 1318945))) (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1433647) (leaf 1466419)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 1515577)) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1712209) (leaf 1761367)))) (.fork (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1908841) (leaf 1941613))) (.fork (.fork (leaf 1957999) (leaf 2007157)) (.fork (leaf 2023543) (leaf 2039929))))) (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 95119097569321)) (.fork (leaf 138000051691561) (leaf 95119231787051))) (.fork (.fork (leaf 138002199175241) (leaf 9664815120)) (.fork (leaf 11275427880) (leaf 12080734260)))) (.fork (.fork (.fork (leaf 12214951990) (leaf 13422911560)) (.fork (leaf 13690830859) (leaf 13825064971))) (.fork (.fork (leaf 15033524320) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 9866182672))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 94567664025616) (leaf 98965710602256))) (.fork (.fork (leaf 100065222246416) (leaf 9664225296)) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 123154966773776) (leaf 138548129792016))) (.fork (.fork (leaf 139647641436176) (leaf 11275493416)) (.fork (leaf 11543928876) (leaf 12080799796))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 13422977096)) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (.fork (leaf 15033589856) (leaf 16912449555)) (.fork (leaf 16912638076) (leaf 17046683667)))) (.fork (.fork (.fork (leaf 17046855806) (leaf 11275624488)) (.fork (leaf 12080930868) (leaf 12215148598))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (leaf 13825761358)))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 15033720928)) (.fork (leaf 16912769148) (leaf 17046683683))) (.fork (.fork (leaf 17046986878) (leaf 94569274638376)) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (leaf 112161460944936))) (.fork (.fork (leaf 113260972589096) (leaf 117659019165736)) (.fork (leaf 123156577386536) (leaf 138549740404776))))) (.fork (.fork (.fork (.fork (leaf 139649252048936) (leaf 98967589650476)) (.fork (leaf 100067101294636) (leaf 109962706092076))) (.fork (.fork (leaf 112161729380396) (leaf 113261241024556)) (.fork (leaf 117659287601196) (leaf 123156845821996)))) (.fork (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (.fork (leaf 13087653934) (leaf 112161863598126)) (.fork (leaf 113261375242286) (.fork (leaf 123156980039726) (leaf 138550143057966)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139649654702126) (leaf 100067638165556)) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 117659824472116) (leaf 123157382692916)))) (.fork (.fork (.fork (leaf 139650057355316) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 117659958689846) (leaf 123157516910646))))) (.fork (.fork (.fork (.fork (leaf 138550679928886) (leaf 139650191573046)) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (.fork (leaf 16913031292) (leaf 17046683715)) (.fork (leaf 17047249022) (leaf 112163608428616)))))) (.fork (.fork (.fork (.fork (.fork (leaf 117661166649416) (leaf 123158724870216)) (.fork (leaf 138551887888456) (leaf 139651399532616))) (.fork (.fork (leaf 113263388508236) (leaf 117661435084876)) (.fork (leaf 123158993305676) (leaf 138552156323916)))) (.fork (.fork (.fork (leaf 139651667968076) (leaf 117661569302606)) (.fork (leaf 123159127523406) (leaf 138552290541646))) (.fork (.fork (leaf 139651802185806) (leaf 123159664394326)) (.fork (leaf 138552827412566) (leaf 139652339056726))))) (.fork (.fork (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 139654889193596) (leaf 2433163))) (.fork (.fork (leaf 2465803) (leaf 3088395)) (.fork (leaf 3121163) (leaf 3121291)))) (.fork (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3481739) (leaf 3596427))) (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3776651) (leaf 3793035))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3940491) (leaf 4071435)) (.fork (leaf 4071563) (leaf 4186251))) (.fork (.fork (leaf 19932512272) (leaf 25301221392)) (.fork (leaf 25569656848) (leaf 26911834128)))) (.fork (.fork (.fork (leaf 27448705040) (leaf 28522446864)) (.fork (leaf 29461970960) (leaf 30133059600))) (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 3088403) (leaf 3088531))))) (.fork (.fork (.fork (.fork (leaf 3121171) (leaf 3121299)) (.fork (leaf 3285139) (leaf 3350675))) (.fork (.fork (leaf 3481747) (leaf 3580051)) (.fork (leaf 3596435) (leaf 3678355)))) (.fork (.fork (.fork (leaf 3940499) (leaf 4071571)) (.fork (leaf 4169875) (leaf 2433059))) (.fork (.fork (leaf 2433187) (leaf 2465827)) (.fork (leaf 3088419) (leaf 3088547)))))) (.fork (.fork (.fork (.fork (.fork (leaf 3121187) (leaf 3121315)) (.fork (leaf 3285155) (leaf 3350691))) (.fork (.fork (leaf 3481763) (leaf 3580067)) (.fork (leaf 3596451) (leaf 3678371)))) (.fork (.fork (.fork (leaf 3743907) (leaf 3776675)) (.fork (leaf 3793059) (leaf 3940515))) (.fork (.fork (leaf 4071587) (leaf 4186275)) (.fork (leaf 25301418024) (leaf 25569853480))))) (.fork (.fork (.fork (.fork (leaf 26912030760) (leaf 27448901672)) (.fork (leaf 29462167592) (leaf 30133256232))) (.fork (.fork (leaf 32280739880) (leaf 33354481704)) (.fork (leaf 34294005800) (leaf 25301450796)))) (.fork (.fork (.fork (leaf 32280772652) (leaf 33354514476)) (.fork (leaf 34159820844) (leaf 34294038572))) (.fork (.fork (leaf 19932758062) (leaf 25301467182)) (.fork (leaf 25569902638) (.fork (leaf 26912079918) (leaf 27448950830))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29462216750) (leaf 30133305390)) (.fork (leaf 32280789038) (leaf 33354530862))) (.fork (.fork (leaf 19932807220) (leaf 25301516340)) (.fork (leaf 25569951796) (leaf 26912129076)))) (.fork (.fork (.fork (leaf 30670225460) (leaf 32280838196)) (.fork (leaf 33354580020) (leaf 19932823606))) (.fork (.fork (leaf 20201259062) (leaf 25301532726)) (.fork (leaf 25569968182) (leaf 26912145462))))) (.fork (.fork (.fork (.fork (leaf 27449016374) (leaf 28522758198)) (.fork (leaf 30133370934) (leaf 30670241846))) (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 34159902774) (leaf 34294120502)))) (.fork (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2465859) (leaf 2482371))) (.fork (.fork (leaf 2695235) (leaf 3088451)) (.fork (leaf 3088579) (leaf 3121219)))))) (.fork (.fork (.fork (.fork (.fork (leaf 3121347) (leaf 3285059)) (.fork (leaf 3285187) (leaf 3350595))) (.fork (.fork (leaf 3350723) (leaf 3481795)) (.fork (leaf 3596483) (leaf 3678403)))) (.fork (.fork (.fork (leaf 3743939) (leaf 3776707)) (.fork (leaf 3793091) (leaf 3940419))) (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 4071619) (leaf 4186307))))) (.fork (.fork (.fork (.fork (leaf 19932971080) (leaf 25301680200)) (.fork (leaf 25570115656) (leaf 26912292936))) (.fork (.fork (leaf 27449163848) (leaf 29462429768)) (.fork (leaf 30133518408) (leaf 32281002056)))) (.fork (.fork (.fork (leaf 33354743880) (leaf 34294267976)) (.fork (leaf 19933003852) (leaf 20201439308))) (.fork (.fork (leaf 20335657036) (leaf 20738310220)) (.fork (leaf 25301712972) (.fork (leaf 25570148428) (leaf 26912325708)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 27449196620) (leaf 28522938444)) (.fork (leaf 29328244812) (leaf 29462462540))) (.fork (.fork (leaf 30133551180) (leaf 32281034828)) (.fork (leaf 33354776652) (leaf 34294300748)))) (.fork (.fork (.fork (leaf 19933020238) (leaf 25301729358)) (.fork (leaf 25570164814) (leaf 26912342094))) (.fork (.fork (leaf 32281051214) (leaf 33354793038)) (.fork (leaf 34160099406) (leaf 19933085782))))) (.fork (.fork (.fork (.fork (leaf 25301794902) (leaf 25570230358)) (.fork (leaf 27449278550) (leaf 30938939478))) (.fork (.fork (leaf 32281116758) (leaf 33354858582)) (.fork (leaf 34160164950) (leaf 34294382678)))) (.fork (.fork (.fork (leaf 19933167712) (leaf 20201603168)) (.fork (leaf 20738474080) (leaf 25301876832))) (.fork (.fork (leaf 25570312288) (leaf 26912489568)) (.fork (leaf 27449360480) (leaf 28523102304)))))) (.fork (.fork (.fork (.fork (.fork (leaf 29462626400) (leaf 30133715040)) (.fork (leaf 30670585952) (leaf 33354940512))) (.fork (.fork (leaf 34160246880) (leaf 19933397116)) (.fork (leaf 22080880764) (leaf 25570541692)))) (.fork (.fork (.fork (leaf 26912718972) (leaf 27449589884)) (.fork (leaf 28925984892) (leaf 31073468540))) (.fork (.fork (leaf 32281428092) (leaf 33355169916)) (.fork (leaf 34294694012) (leaf 19933413502))))) (.fork (.fork (.fork (.fork (leaf 20201848958) (leaf 20336066686)) (.fork (leaf 20738719870) (leaf 21544026238))) (.fork (.fork (leaf 25302122622) (leaf 25570558078)) (.fork (leaf 26912735358) (leaf 27449606270)))) (.fork (.fork (.fork (leaf 28523348094) (leaf 28791783550)) (.fork (leaf 29462872190) (leaf 30133960830))) (.fork (.fork (leaf 30670831742) (leaf 30939267198)) (.fork (leaf 32281444478) (.fork (leaf 33355186302) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [4674761435005335321266385850369,270830966599484475659948034,4040896236944540014442923462664,4476666848432160529054062219376,147385978996,319035490701483669138864181300555681911,249914985269416724659593102111327424638,10397347780615468719630871670534841109873695134828451991691,1633491618855266675556297331061085337686156,265862476033365626952860601650311073933,329669314667782341296265542130132848782,36997412993723310739679069849522320,319035409274727554664651217962120777879,139865002136,281815159094115033863545688605492252826,2482854356379633716879521322909747768463515,265863855316467392913848121517423464610,45110475893359959425771834543509675,140940972204,484807885930895959371387053,18956766014729753182909083600838352734675013823,139867361472,265862476152207873676006382408867254465,17886460906318345687188853634374398122149548226,265862476033365630199739766799394672839,146314006729,1633483645677465335101701452041166331973835,265862476152228425857607645678338052304,18418250380649432011517205115310291,145240330452,18418567331989838239479334831395038,4318229862674610502618921439462,265862476172035466486209758873743003880,18824324424095979590810715439763691,265859879558094800544794316312158933244,319035490404370804974719485047160705279,38944762012251705215302598703190272,337644682622688420911639707092166512898,329669314529129430709121967186045833475,329669314647975301553125222643238703364,42918232394773811676058716882440454,281811994919366157507995793282596868362,2613538739826554216375616409903186559635723,284473939723086812436538625628543783180,45168411963309546669327614862545838586639999800619989073250162794822111519,370019630803456493704820696315466714019129371589178119480797274832687023526181,370019630803444975172404523382206846991931715552081442758404492988409295933742,4050843282868604409090628489524,319035490404374431752070216153469817142,265862475864986437616253342092771201336,215853524204576712473506579500600763989041475701246842864683155909138686854098367579427131,200933827104846185352358126761630080485750260938333073395331554272721533723811828269060415,24649471872273873033214134223773618255711148287455982021913931260673522274444381786432,8378056121244389213703767146239115397849714515198097726639990791589726083397709173073685479166273,8378056116271156849611328147530549219667208999072839064020068861996027793405688981235380087427394,69726994908580746189397706073674011493454549076185659761263466324783574580226420981904747550070018371,8511596058174174856886123684182981547958166144916373720023816255392241376230014926202101008175428,3787091574082927000525480338296999889415219420835374192781443859978874924722295109,571203542291093472783546008155537502154379666032112924765366710013127069283540103705915428698269812265286,38483127561221655903166439199279720178516193929439156550951746875774407064633036462271292629354343958215100207431,3050424501049698372594479272264,40242836246227191659959081829175626,145237971275,147386044750,146312433999,265862232723678548598829126245079847249,265863855356060921989595210821954703698,56226991077920275009883,11182284813075556605964545660575170697285347266140484145501,56226414581983599497574,2308629782568754278569007318326520428368231,34076795542902018729951588998320490,118672370257113556671748626145147490779134743894060858699017257310786706255039095552306527064407150960,2776874275948862207846892953779184999534961,26349307153878993221863596532178940262628608399802881833420918685865529555817637351794,281815159094116242641683191685897785716,284473939604236106184404827827779015030,34888270203713845317000629931151736,196739374185465904240951760203689398650,196739374185455023465907422772567740795,196739374185465904240987789000708428157,146311647615,196739374185455022727911539234283032961,33103031866897103370584529874162051,148457951620,329669314529127012709926804134576001413,265862475865002155865607695309296112006,281815159004983351034890149853662548359,319035409274733600474593113404538360200,32845106261348958992291730468976084042418942369233233787363192057415621544946621223306,269067110492977004555579853972213166099923369840686499475637709243402797637438696709427595,303082807254484882484119864774075093388,148459786637,319035490681676628510171989515533554062,33573607095933607393886528684034903632409844933877786107832621711067710651898574410128,26612502229794678671862617197515154,149533528468,148461097365,265862476112593792714022118791179669910,149534314903,2700651024622608480868969384942470551835032,1611688953327396108664205239699588241265049,45516262685145530513867681840501148,329669233399483760924209078747272843677,2482854357028740152466532808236059095994782,32453905637567794908869738300445087,147384471968,271180036964461581656358234543937556898,44542310883356645489690779599475108,150605435301,265862476152238097264218605906458841511,265862476152207871757418897952702206376,11285489357459730314209831646181023540432605614,329669314667782341296265610300122206639,30505982130226771147785024806064561,33270065081525987497192023049639189968176124195848163639277453132029445794420859867580,33512898693054203631056955787992129831506425050729681079433929683246808830071510929855,45434994447018386152554990564086210,138792374723,41944676733798531495709248820711876,41945152189828673927506035142103493,139863691718,139864740295,139864936904,139866051017,42269195287456958222492404841288138,42269670743487100654289191162679755,145236660684,145238495693,145236922830,145237578192,145237840337,32845106261351609262928390757521545207348097699805508119003619167399060482032220508626,43893531317140859200334999466349011,146311123412,146313744853,146311385558,146310599127,146312171992,146312958425,146313482714,33087939872877175126156663207329023905749243224114751227519668608632984580597272285659,33087939872879825396793323495874485070678398554687025559160095718616423517682871570908,44218148851594272756155803854836189,140938351070,140938744287,142012092896,142011044321,142012223970,142013141475,142013403620,142014321125,43242750948432238402841872903016934,147384996327,147384340969,147387093482,33330773484405391260021595945681963769079544078996268667676145159850347616247923347947,44542568424457712653901311507501548,148457886189,148459721198,148458672623,148458607088,148459655665,149531628018,149533463027,149531693556,149533397493,33816440707461823527751461422387843495740145788759303547989098262285073687549225472502,33816440707464473798388121710933304660669301119331577879629525372268512624634824757751,34059274318990039661616394160740783359070446643640820988145574813502436723199876534776,34059274318992689932253054449286244523999601974213095319786001923485875660285475820025,168822341306323534442644873271630107130,44542112777886345611356556604084731,44785739406633699313910045381366268,43893333193531506056603218662593021,44786095939414070378605580794204670,45110614493072497105388736814780927]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 551224909110112784031265598060958320502317839713388135267857212289147773233537940168410364086145581027747059271410674819031736137927099537631742364966626510178563591787439620126624350916584485775429115128894390700825681058782653040425312586849896114705028203311379895381665791473788834501865685111709143703343559419777538794407008938518961751278843885205141335729465380705528944775548474565622545795229018301171119474143149833845533065190160213298569438725508879971647377560499108959203084600721676868472954760952336204704740268550506193155477914423886989992953078367237412293242463778175003825645550071307991149786099608494777870821688483212832193164493305172038231760577078842725062331212422383685894951060453607674946464678284354534280939934257862541992915681989366259005002811767169958740272308039801384030678939360929379019251415903091587529326432496563801563197871792149111737515774221789689571576882126631992688114601626454165975177979208703864326791725419667520222300192122578052427083137385452198671714854365156744470771735873085265190872493049621871185720876553539616199417474844993350188038010327729813421545725388301404113974441206309830741765641318775022358945192218279903361511908639557501443468074172624658256214611847345475784840980539185344212785942434172293288649641357936854193542560879217766736466593129846244696713026569607023306009618462898437969281077123250603651535319349814210753404788232480575117584766757664101044174449095411180582398647953355546016344594388966836643095383182344721784603341412349565704712809331618372243930991079222295573395562925412552662939074031619723952176780567622270102493030616886574296644367810760304274146798456796801172774945268664256554651530180618930040797994590277060514761253571550844282269804972513464014419253014295122012086809816515509907628679895995700562468984126429081656366085955211960082253210537984551428359524635043101802293658052479838196371231746506766834145778754249086265313960865586411044085755962918175825217609369773940957295319395543480694354826244687756688687353980586799739694452534788264413742857220554597555342214556760396521571582343520699181338206635907244499008183801803728483674883868179669226478987493268610986367701156771355128461993798669264700388917077648840500242069779078279817308779094029316880514341163044585358822842684771343300118775075526136144863575871564168306382079022056364928471549996344314070117932122850691441727314324799153393589873957796313954931525093038053244159225050722346813233099254502074426733439835725864066300148044804456539062577122382656940004560068631502450591950351659474719318744564053943584101556814347634382643461793296317474563158972082429427259980156028705042064547386036847334805887415097001650607699229548495094419767820952529140327766913344557369505367054001700076175334531224240044819765188769835736286258942225256884127341606982938817958725049007330956007105925601268768892907892917445375531710957881786521705244840830390046646317949345705741906955368293544040624663823617823513736868268625335624671393311629786049712687810987930578479425083333246209414288612632425205249565059966533155790928833339800984356301123754104049150366979983178119717617465218600548268532981743091985570722223231764317455790351826101315148984261180973199799048154576186383128339529685202386557452660726689546398681730679243960353071338218348185119850805314674852735205059780254274942101668996841703908066566202672868898121671773025860760528253739044417365423304457229088760313398371795500056726917919371545853162851289223492864085285527010258139747667522826221393193551946286478098947930645388247925042094298216847383106175126923362707566174002191040599731310305661223980149288752523235090034221432875524629466390594663862376306708234)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [20771099043283620086169228716380672,20771118853951321331077884498940418,170156843362579415745898321645895422467,170159358411083247937959207696434467332,170161792300235686138410081366589772293,170156843362579415745898352436516950534,170157411299761297377598508760310223367,170157735818314955804325291916330930696,170156843362579415745898339242377220617,170156843362579415746006443225620615690,2297891165050670612877856215565,2248321579669011972827378881038,2248360270018182584582919164431,36672854840491327065958419338990098,30506655569610208934435771281084947,24528055066509544110395279145706796934295686149698861498453558871181827847144998441492,3327718239459457803828832244247,4040897443361007893925282976280,4040897443361007893925283369498,3763492480381300689683561189915,4318229862084260642467617575454,4040897443361007893924746105376,4040858754192879256252285456929,2990996125904086208418188562979,3050424501049698372590720651815,3050424501049698372594478748201,3605031317730906067128516219439,4714380351523042100809141457460,2654235326722504952678078091829,283144549279841255679351079270186553910,4872836678913042282991576289847,4833217761362263787724288037432,3723878398533908756916214698554,3723878398533872701730916667966,4258801487528998338446389350976,283144549279838837827711850011837141569,34401264537855839076643503055573570,32453915531416555043027916178330179,34400878286054996355003299541553733,41216391921714895130815393932153414,319035409274728764623614601508596748871,14486373322401557210906814714983824557999675021260915301123162004455533281029970537946081464422984,8378056121246392598421330431054465675883410681824951146060028096166226270782379303227516451820106,2314058351407430648802388578612823298937419,2183405872353313682518170015185293853069900,38944762012252295511121753501864525,329669071140214182609396199533116396110,265863855356081473728528659517924708943,265862232723699100337762574941049852496,32453885830527166342785339377586769,4697647407375690417866996972568325217104027579277240789899128561338218411414363534743528812588837206263075410,666212469398547336693089140053536018055196671415408896648088698966624244415942725424367647162674597261889487361282648,32291636424574613711617968346075737,199398154735203475227950520508493468253,1365027924599411942807367939304759144180458467222622815,364891908741540593091378091121184084576,30506011840787713996911622384947810,291120890849837898483458291631384105571,33270065081525987497200255594107184307731510110392488957935499693241969264965213229669,1269246953295293873207206911175704464070579233743966823,2204197769158415745557601963882362427873930697231790267254938104382175607969675046618426511976,30506011845625926573037897893188201,27747534802792970719015794819928683,33103031893493618976058963810030189,34888270207340622775844516380742255,41216391921714895419078755432960627,68633069173014303263601003617334499738363353166141368334863734526113037760060740332759349560934404724,338973910638282797921386219200703304309,329669071140206929202052464347744572023,329669233399483758415451884722773824120,30506011845625926320801134388351612,41378641286560870788007003403784831,33103031866895037335248278162510468,16815698448429446380224534760488753492738019979,16815698448429446380224534760488786478623724179,291121621571191648023484453335724659349,2776874275948812684198773618759633624568477,369546073332454777291742920949313376930,34238985495088146722386423364817575,1022711927527255616782596793610781126863560423986317053236923209254983199710283161083887227563,33103031893493619390405524838421164,8378056118758501539911873422966674326378153033468930764432372438406272687119836124418619220693684,2052698894058695823760063298294706249765557,32291804823107943934244923040174774,7224068506856297143,305741587833946313483445275512317285049,3971621163802630309371117048508,3724022261739514582722989003453,36835133924361464179372770690437822,2700651024622628278235387434921247276274367,168832401381554651715684046042964955841,24016036887874255834744861137048261,41216391921714747845126165756547782,2384862337355084327948913244981289830519500,149091008780065036875210723805539438836380535886541,26566338151190611399375,264537061606031335744268153004509729490,24989077518643758166356126262235859,1520705618576899636024408867811401691915327575013593813,148883677931164104082611294525760213718,12457620427381961818311958175356976554144763094205916680919,37191879002803437998811,307093723763662277548085986,167500901706355972364752476481194300131,34076706411219190308679180481565412,40242836246230734011422724123431654,5358072899601013922925197595370,571204089437567440779594492246176306349440135416097839982118191974693908640358248429854766096084665635564,21419521989665897448954030291260142,53119223754812275809167459208867575483466813262897898773880489651076600564,319035247015451934377179498607323124470,18291010600552719511100668492730585156134822720445387786178845878294664139772945100096246271972089,33103031856016475846147687948915450,435152680999422168651297566414232509925852196345185329978776471809251286192891,199400832379793295355993326545542648572,329669314529122173022097551713954697982,8378056113287217431147180540388294941552263516767747757726732881502871633030673871099323988054783,33512913523490423158861774798236677374047490556284797642404133601881477035555356676865,274537909001239311398862588241716978273392449677225007397560296828179572633069519546880773,265862476033328148629048984453708780295,32845135914985607150994156473849856341415728640353575391755467403374015426855516508937,8378056114281863903968563076120352450066598173261395531412122757672706174946525762007527867290379,8378056113287217431147180540388294941552263525748675408328112107987007496215106117478475488563980,33270065081525987497200253987169140048741234568430396616772897171038975482172377928462,4040896234435188279295571399440,1022711928012922839839912484873035795734231799397290222257871831516374111624070035485835662100,3763624253738522689211404784405,319035490404372015081094682800634729244,3211666669366701461346791100682493295813825311,30830530399284353119650688324735776,3050387024349290319090063381287,30506011840787713942842038577435432,30830530399284353119650682955797290,329669071140206928759258548984677405485,1256606171276043423520212845338420917876045558740874518751636803463267626686601662669211221983714530038575,922001469096855256270232323756314598738918781214921521,4179574539400897930092743856946,329669071140206931710809658372243591987,1256606171276043432472152465644582103409590161177816694866377339961440923764145581165220838191954339042105,18418527708236583984446342279828287,26612502210451127562158214848222017,329669314529118549048597859022709199682,2613538739664294948008883855871606810219331,36835133924361464071286379633546052,329669314529129430118718006656287380293,319035409274728763590578918982352376647,319035490404374433523083748017005663048,38944752108731390824156412240728905,329669314647975301553089130066223829835,24989166718027760831789250001376077,281815159004974888111430989679873495886,329668097535028354859142040314178966352,281815159004974887520666802760361186132,319035490404374433523065733618496181077,33512928344877845535334789417008229693539556216865890824818171389127178842224284144471,68633069173015795233302802381784439984879596659358065308979355009468143748920950244101629360694891353,68633035753398592071605485046517373151970164057521098108191622391050649964272726507632074035726652250,36672854840491326993900825301062491,30506011840789780032221487159350109,24502240267035117713557343269491550,24988770503469386293985801596605279,319035490681676628510171963126449181537,279013575221172737398687510455087604023856408038182538382056890145127426593029038029673315,30506655569609765996367835937411942,4842033775795382315748098055965251640773145733836051878783388840496367722165070945453474509191265859272625617363855217516,5546276057922817645541352936301,8411471665867021508964251645358232667964244189238591562851464245581779788204006768397692172768110,2991065041759606170366186558319,319035490701483669729015869874115711856,249910522465864539920636756203629745010,265865153628345960063431576791345009523,566724052806717477091613625451887881066494618917208984792239496989973163320675497233060144770931803820917,16876708003264511321536723452793720,8544970855610378346312105850266122856904959801577402491427707788149282919472816380558118058726268,271180036964467627318528025610684568447,36672854840491327065965033857061760,272548616055600164830241059249129694912990625074035616527798440920606934645019386044748674,2613538738690739287034784303171655326241668,4642603441686822497784195730418033048212555352127489877576746041387073159058550309614513405735049751496758154,3564770762747576464725160969606996426684831441143128129606119052374037985283806093,38032207387578942035334241579114964356255152058738937947418614888944143440517428055582959776918797361421455201166,32129040406293607051707741412365199,291120891097436787706018624986838406033,329669314529127012709908721558024098706,265862475864997320162473371773761491859,319035247015451933934385583242376909716,329669233518336882371614941388966728597,30505982130226771093715440998552470,30505982130226771093715440998060951,2047258364033811319661387221237602329236377,32453885830529675334184139907142554,68633035745250449259100323780833630200379472545044910230226038272236953294971483038124268458342880157,68633035753398593285869897086689250692563124945065542112517358588282614255295739519896474162353935263,7486541724420017946888783005299233160653646628589686599572427423787207843648503674137277810822798842645713825,30506011840789337310394512240808869,3050435390384248141810139534246,24989127060424436323730850799293351,8511596058176906742454553665228087205715681504102320990321180562553594077672235880632038459970472,284473939723092858836524129850534269865,291121621571191648023484479724003726250,338973910638282798364108107757937169325,4199315081582879372452476130222,291120890879555712981062928029787558833,4040869635853421361221945824180,33103121008251486048833949443691445,329669314667782341886561420658827858870,329669314667782341886543375465671300024,119219650185473417351922274709072580921963269067782537291783634537830435207631942791610293626132239291,30505982130228837183121280275846076,329669314647975300667699495114605335486,181247613132942775188839916603676337493441341592512,41216362200273177273371357299479493,816266682991838818778332534402065935880997815339758458670002770888,38944762012252443229196128323900361,38944752108731390950257203954586570,265862476152207871757274776168365724619,265862476152207871757274762973417051085,88064082684265388579458354926576940200062487040976,8378056118758987207134930738657936581047219864273572571375263255448009317607253109900660670206929,30830530399283615249887734573470674,319035490404374432932787937660447495123,319035490562834385624363287459046364117,329669071140206928759114396404884706262,329669071140206929054478511758068159447,33103031893494947555998623135732696,40242806535669791108290323269817308,33055370911572644823512820195527215238766263671765395651624507603248867608512443783274782993930301563046356141192429498274781,291121621571191647875658270575586644958,50624458274708531059996956154814520876703485532359151570064355,369545018587740310148280724233217184741,34401264537855543892709526683784166,40242826342710419710403518674768871,33103031866892675971851859368383465,33103031876568657501454156169384938,34725822705595227751661480550208491,33103031893494947573991031412364269,56432062001271746427136142022760547700643345569539684320358501278500262894,6791441433288086511,46935259028087930655625917956267360678070619623833232420454867946552431600,449626692154088340994208327129365346346664960224882902737319642147137258001393,417060167056093161031328987595671872262932777037671494101222196644911690290162,418869418450426226584822284236432620823140120548072127914338721395035332940787,370019630803433456640503274935892409697541845767255014960192553141696981373940,413441664267427029924342394314150375142518090016870226474989147144664404988917,397158401718427788211460481837674165406366333250754454647538189905366035731446,26349307153878993680194209209134658156052946968845284641294095078263705851921223390199,1743213026321420719620910224376,4159765080920656583240406111225,2060145019929749903983484867578,1339513580434639072724848902932259241923579,359067793765890657222759420,24826887607559927467183769577952253,53119223754812275809167465420249534139804215628558437818083323188789908478,24826798475877689269710307633239039]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 31799359664140517027739438990663804140254948365887273757020384878099471479039183009259973710730109098963062492089492467991741277159068667210026738325896936864442440586358804743515910089738480459982970464401204083125401740608758952046023346635495372833779160965912360390659510685111090210658879901440576238940124027736318256039816220566147416825299501962018982325163759458593218174320080365316783500369907377873156803445636468115143039413311621531640164942838903523567817260686992813291231727122513374031327254280105459154231722591063301037671200144934562400413900183015859675939475030455364840861685946821344268290981237371173917949341589980257808592100941994582590917110424646002932926187988930274634568810006172741712205577124748011329418249423152339132610801422423757909637004557013604206558744736546449916730959468016860878476329160796397237566545198148657847864099288641934444944009419788080451356727825434822510837818391724762980500990600130182664230409239967988266131178054505003899390621465069487759544818361229879152590792829156823211035250415152223323686599217447045655543111185815443494564653201616902280925479900243383647493116598094889354224431969861592370846231931086480263707759570669013809288071274801501450868355058073858622596596717961341250550492256417180141082585939972902946752965325739638615470230124234416669362687385690357739605316479501181268054066892329403966804237323975339092937457878209455005167127632074769877253218822032433171660495488993070425104974518051853167282564268402716646008262746807733416586376527496178991290530986419752230636498235026755044036557397078093913011798731989840313366103400796329216359503776205119818212671055008419961032958027973313863063617060566000846395204618949247621682334103008957081378586793241236204122121752295786854036433665499538361890951171434335502469231050076956313797550546950646851164131393259570517335792617310262334539739169215647800727366941917263350122712803567060680793860723425135933151298056645721216161054396431938459162992859342527456609939734738544900083432264946962471162734878275506064987062661762777474265107478335453405271628913034853138969118762449441763665224603213142426658262044605783164073898815106001539687332633256047471783155067590644089410484004881404527621972085813368949604030303798338204064914953396730052575773232449113136120159492295930330243191886499043547653633170829390766684228003452605128722744600373868846403557396856885095261148606575054026408074600435826560154719343915059113147889471286514312093243150465561932832415991434026641509269708251296735784238032997913269196377410059854783846463033912537211795126832079187507232238598040830354620665081902212766185058034884702674580608876960355607142938181519574374476905699271226234201984952895192518464467509442372192776195444233182448562693141860522376643461485084017701112329287633053832633133163286942976909504214908578675038342130776040980369639474718270744956226212801800022313527829892443827249060552696222288133332388663555879027121270503294915318094258347035199102436273927832307683187843590529020549591944294986052360297247895209979093467626829345302692636681499553380441620592968085904644243876750034246682545162817155762217642758447497790292104847022596210290659244071282594780720365865915729942825473842011959638696721608635497592846349523473234626488541445218989677127992874815308201556071909718240990263342777399996123448999368269655827189738906733592412214402300631781926608567608781305686798952865418995979651142587810519253247456598920192175504982087398367917888239210142835288591731107853973189727820427695817011742574150696135689275058874261462070693854322362766968063667763094311983948903054381507012873101533092592019121069212382514492745162179375552787477518325645812318690051206515935740087639160160214475362043805645878817646048857873193371146991406564536290114826338609271089729036023303191213147280203891686217670115445701577607761053809585386887209682536568617468804477483317323158828455740706492983940967758316725870909390833475842116449658200844681184443155932206642929401874180483754593702950567523365611332918383241974007826494488185050)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [21743495796512383939867094728938496,283144549685900096117675172342810350593,283144549685900095822527267163457524738,3050424501787514074752730403844,3050435390384248141813898155013,38944732301690909958125396318753798,38944613459448024149449728915936263,1022711928863085033986978812384578329575611654034574387668773517525502523040924184929968329736,282477826099539874121385304745142916105,266529037142586083472810039644892959754,32454083905771664273469045863879691,5397723248485628998554175280140,5437269626206829298261298418701,5467009204911340248280034841614,33103031893494947573977835125314575,3387150244481545789673023673360,2052697564505547653836002778307406487196689,2052697564505547653836002778340392372900882,124842764590729445408031835157566055525336965551027828188996413173024677300542208079303699,124842764650014995097645567001103002408963842432250138860498930538917122602518144895947797,30506011840789780032221489575269398,3723878398533854649948206535704,33103121008252814646752820758975513,40242826342711010006213877380420634,40242806535669791162333526314456091,319035409274733599146247396112355824668,1043087262647751262977551983675063825305781224316900669307320473699994981646786856099106001951,8378056121246392731823769992764011763688787714313597286267570892140502571817436024112319023289377,149091008780065037605456717042326952270141921432610,153389335131519512465722546844419979780167327032855573025986456034387258640259750993821461030527046691,922001469096855259593302313218604280998436431915783204,54886070819590660138750756709610493999294297159773517732002095852369220647,51131520806936593438386249520531792153160893878912827445993682674622403625,45168411963309546326042620455524442162243135726957613462333261745259811882,50468953157644699314792512957753197709725587417584470336698080349137671211,3030625928657217708396455760941,24826798475877689269710310049158190,3723874771756449886634237400111,38944732301691795347797735627559984,272548373147860891012654707070066930844810581443675404475701439914766039594751106002457649,40242806535670676552005861328294962,18724284073672908252605328735995371241320582733493171353102612984877897009237801566741914364417075,72151907446712829313423062012707419886595873875604771610521335849522130718791384991842394397351134735855771980852,233350872945350490990253112,2613538737392645261733671389052576612750395,319035490404370806155329021205692814396,271180442929595319999638632265054622782,4679299418448737853435117995019728632110861379866721604444479529053948780024805444727542876073628329748993087,69726994908578259269562481419126793582296738319169352505109537401781324257155429537711591842850018370,11240893310916656051051421973447144351342859334,30505982130228837165106881766364236,30505982130226771129770626296583245,38944613459446990969652016743191631,329669233399483758267769845742040519764,33103031866895037335248278162805846,265865153390682024259572017104729674839,329669314667782341886993766230840054873,329669314529125799651982443004286211162,32453885800301659398955601280635995,3763624267462954343044491383900,24989127060425174265551396977382494,265862476152228424824644020745326302304,2613538738366220733375176948666413886739553,36835223056044292726752563427382370,33103121008252814376552237084906595,1022711928863085050270241361393688851662686883993684489489902502364430590996694527003394053230,38944732301690909904082197569082480,329669314667782341887047811617607128178,40242836246231619887547615263855732,319034273459790960130052846059988718709,2613538739826554217584394655565228205413495,319035409274728763442752692241749251192,2613538737392575932254439693493984985879673,1269244030291959327686967436775906578484686077534147708,2613538072778617655087867055298523621790886,1484780446785067220994414897568717773987419507168154797,319035247173919140771102373584718271664,30506011845625926320801136804271281,10740997938148754691748276471768332013820502823822985270452,33103031893494947555978831926138040,48413741444410904733205315135408878602790135834883557985621177,37930847710032937620667,85177721398588035625789483408068784373769532176195290152998076,5527940205122689362596136671480775165460012402577691081036889618912307057843726179194659392418448366292174375773572437183,4068700650090084463278834902050535264728775653935658063984825333587042837704742081,4068815537553624612941481726387223572262348820248568504231958232908675689013056707,29202602088428146695642238874789492488050612620357262512800365141986697933583574111433,28485105849996857185483,329669314667782341296265579513528194252,566724052940281871883089150659153909556779112132427375330825864062407822030834351864525938559114239546573,4040897444689551778397968143568,173312598954901591586371043317733669269338960390956760756455777368670204217948465804460788937997257475171462364697286155243623641,16226957768730665740421124818310364,170161792894512194073850083318678820076,1383067729964322290150238304213987380172014,22123727757166311513620549904851856365577508082,396611798694783839556142112187066295697805249262219105654372308212,21410087558648823516468233765122735328199120118,449626692154086687856646231891664929679463452273231174733880389806033300100345,435152680999422163428699858765578941197804704190026104228948191805044158895357,82973991668134652827480747117401853911577744940402101077428624261988681321835076975924309114812487784679267112192,181237443916895035462965263866134124828507939214594,319035490691574103013900472982969193732,37930847710032400749830,35569087902284641604872,42724534975367907500483607284408583877716239226986388310882286598248246405169692705444456300964222427301047931165273187947798,271414324885790968337634801833634093541864578612882678938287524149639418090776,18214307016412361626598639997920301009264268312549252348795491291883374044967858181403,24989166718027760777728454232806684,138255371325052250088146331120909686047,1786151796151586728684621449811260588321078940944415038067601376365906482870457632,539380200638646151765239076949636215761227231544599294332477116464348750379675336433565477312417565256510228276974881,22123651519957847875628673539332197782985381154,303473439558738934466876709,181247613132942776000294778835436436262415689061671,8544970855610378346311201224636382519873392254456871063834605532721548684910926721260031958324520,1372182016887044925947309922495178231977266,68633069173014303445718771717026653944065510920134645156158046344257293881573915365994369187618231604,18424843866187916938026794493977748547823169691136587833120424337534509620266086141977914071586103,168831510064827929145842438896233223481,41216362200273177273371357299250490,1633469684808157361949505861260407424292155,34888270207342689117425546511815996,1786151796151586759950212595883166667671834990649606376842642636380741835973301569,1312283015550730000855386471952235482322244,8438462911337139104350621743027527,11374757674462143472085528582306321488478737737,2931641506007522030163795940682,338973829419506653938327470831531136331,2613619156984484239376947596281804096935247,304679708957119553554814288,38944752108731390896214008426141012,22123711415636600998744714624273930005414942039,54886070819590660138750757805692093281161270576499348079397497586386998622,13634606934320586130615689331347668588412543558502762616215,124842764746353106398044728447551268247659929118685210008886103511146971363602166293468614,2613536078936475397094898540425503969056200,2515525453640998679885000294849063730746829,1043087760578427448354574282147204007684102917280081834064415268487221656040950079697694758381,1520615370627721658592220653506033720947281098227488240,15543226270402429347216558665537046094406633360050408668301401850538305843807514007036,10128663332593215012073096336127786009227538468268693692011878010618270345924520660072336270442585862460413439]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1774324448772497644477043049783432123670765018273531258918907274832536271139878259698611765162601882551643981971088621612662829055230795650954477719859359886177136698920587005717884355395236903033364839668463278871607601866302626250491860363348344073780394118267950668047127800529784610879215352632770123835040168995691467935490145121749651637870114985475219951247267193607487783502351145372629606696093129477664173404615071120189549211564637877345335678180510727339781130559462122281173230520780983241124156490613619256854828236448741215478000993403257127725726776003375686735605615324967894738133714784361146691034574763362539652290781181918750875602846781839614070012623402226671995956849798428358455484785401665723758287487780559047240650314552260306061846400962099361493058903224735196515554350057996161861359357487208058301134592372883855253444063979554597800096764086000284685304907660638829275215844442273741815587298475431973699850520860407322893065600810758841933015919086107821368456395244545633746586437986649603665653003004850409646331399255970949610104485319362374402391542956417455753719876289396308692268381517113037159945727765179650461551141979813477542941813067137710768274304830460785818594881031141453757061537164983204303508759067626893769616359048094073111909290627522788172735301968567788573616664858282694326694790511454793654395677672816909436393046361297020121919723198873083140171314410423788475129761787505262924879156264735116360829184145683512624049222232988144342067431701274918589434050248494873855375779023103029773813487031163370711819789229305868198759046396263220809132168090789859971450527705579263164828063185684566390749440489564730043480183086006699293057467480202986193280981897558158028136078295480629798287920081979796248432978152911510601192046087620698638691907401954427836241920382241940874180730513797499888607733984117741002700950669871681625999521523768122680726037781173171468428130048180641882166108637925050756174312981144823434312333937046459410335227394103838259028213495086193134460340403770488866668907589141532539897147299178431374539273310192059503642351753609565932385290855967446871824103499376881986857885001890665216635370494067826311024420107447511856387524660912475070168153450724824420950200059443137489190896666320691169918938534722043539499567193293978263408210710442118449231892025078385389870056973377729274281052350457810068848189818005948208208504114904299827425395473337047383221642669957008363007167929693633687531959594167913421313554289331784020281045114651353663779925027570315789244878449933996536697662993702207809064682878827615898201096932596826411034835448607692147606527210263389192749661970932149524831581597708165509001884428077655437153358295382477695568083953244460811569170626206452581405377465312296719834367720675203352612610413377323011305495283222617150152377603507827172326913215865535348718591600225908662311238533920894555654826938140210741477720189554909288809937372507279973814085772088796397600833414372765777350865234933945153583015196830063721337568822130976818672489777548102761920995290993703990400044781149260512328940420540152886855704751856793961319444761592860220724802133258337554505222061047176959397881813577729608510060517892765058704872056424861648930029134428449893834577251480036152682331294307103887141580312594583686858929832412846795198088022317411451245198306995077827041083101312080260449567658265730861136936435064457908211694991203273320928404995721637415126)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [8544987156874335411868177520926800990552753467236623817384503061334649303083384284026143884449289,1664375613897575018056979885341941214708840649360676365,816266688042944117086637481122438683459364364718188909860173059610,291386395944663393343510264,6228792296050676255929323553588430638830548262876429817597,1312278361711281557277399078246698872084226,181602774724732710616052828124695534996346111661841,68633035741162948425351452412366302548808390921746707361421625185155301493282256596990178696703874874,1077387221388773004895395304845735361954675200599295842150742261145589466410159683541066781874859262089035,2024938603241262576326783134769612914317767872603829380963183816754254171860694165831759173458,35038498457975617999291719958871642873957362605242616886253126318331321321255317599359576386285395995996656140117223913559910,3142496010218084649639559316546913306181345379883523565292081215937663305955940206,47691932754542383055370094040908693298952046913077037789417209476548937775686287709698043320057670997556286003757234341893326050399552302630089210034019316648744825,62723451990264778790778,19392231949819658418051854184322942,539843833789498771628511670484662149497910781412194992038043621565571888247234816191572778847809900517258,2572472060214949320210050168439863738894752626333226068633589018392382637750049527840276728220052883618642083215409944468,1484780453296873923282177064293360642673234124901193622,274537909001239311398862588242320193038205917386096586520999092927798846251386940300990360,13384336859204600223441337387872046584233995991262537486279740446429966495720978318835439664371614,1312283015550938009848067245114679184005024,11240887863073605708344609315030391172303886242,1372178694222703610999372565831719817844644,1113221769898130229934612854858823255732170665449779560770757823887229457715597805096147498710397497120691,16226957768730665866535124361910198,1022711928802354408974673734744522246518275826877737063534288286170145929485549361899283945417,9358045556781949779629994545116618696306236477133200646034245284009805888805178902338756711486539450945116109,330333685138090924214828876577005803474,74707140129239177503926249402036893340055621528924975826096846942933646644798851851406764595509134798291955357674,6471005960655105557906700529010314946586138787517208367613248217847791,4763865307964085941245887322101,16816155825822998119084097366943589370735302648,6686764528053851854386779404447907049485563766154091515448022566115324,19536792271601021609473847605104542907820087293,175756991248212582394792564435435653304616612403198,329669314667782341296679937067793782783]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 51443379757688423720809155019424320017882720508640264225407031844935686726138103669606296112982095458383694975644602954995329310392151648605073747021181841847415705159750052199842132275349098249146292277399576758752884992999628255756220623825403093929494908886684368432030615445719071164319970223698771625601719487587300235278240862242240400402798403334756496499971643191450280044453302706042182394278001767088517483006268339601770444485046142476542383149943737346986743254515258948895695142894335151910803598272318133318032994838592835786443036257126036561171165770863983842393811328801670798768869071522309911230021190108162120039469372240857438812465643259051911069065635012785847688929245286231609998385174414672368970339371362492789743110628773935483228839672988077685152151265946398464790906896229143553407778030463339112090081826152399776790255032867825932824955976951568398694698185206043687052742185094478355579150403398855505156863403868462032386680716609440140405402076692083153521416243142235829828135323492775500861309155797741733858818219562466960786810642875743267424862891409386273494395476168672796025057126016349512419220043788339554109309785975129953799361743963702625757452400757116192695121698499164125261172952706294765557506564656164001640027407231961701378747432568630002077126800016419049852538918894478397337551296800526208312289964524213190792453486069054634092758734046005901013314242168529531254689587360495395726170313459500895452210046552540725700974820365711646572411788102300607682368843905266487674158367766339859887397914783678528535328820115439882781124529732895812620284606437418918761230831133049237310956412239802490574887728174383804502488964243621315100134315278438186315710005654481059098814553689683178292342641090760905690803554449939515118535200743513680003487116583651826052708876132312851514676591867745989873254469912824665566808852825509579179644194359848291717683558296502900712390190456861771570068486011743373638684111246945259208524835417904057116487365777816768598151527395237144061250126917899044085004148050316592064051992396079609471805448043768660836842731525481774934732950272527463862136285899169654371905934029155323065128794668740984168209252703842457230114977858671284179079429787897874430656073035903581688621903460176759677657041514276774079172845769274478640806974097931571680672419545053264426000357529629366453790848333467971892245255963547110857020404927621700669245025706409660249568362537989682140650296740646853805364588666911084539209256417533312566806929521081759602204949461282980479395297007225126892885282513294090163545181912889563673765780511694901697247155478125526887070741493073527311974123422464852811639495314848597652895460816913583009451352624802789975850654025467305604156654316500372395474043308416558762895399203131576279705752397762176905242863604124101859514961119693)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [329669314667782341148637583726712723457,6277862086737366986296704781894254361240717379051613460485,154208622461646120771049337252826322951,35374939030194263183094724486666292,167500983667997696181555349524105074817,7486541724420084623149862819620377796247202327781679916109603684854762998409660880766295368430696378254497922,10740997938148754691748276471768332012935005065089398347908,338973829419506653938327470829652088966,40323866849441164827051397409085577,39025792634807457919918773326780555,21807269130471416168529218136557474020207775722480498321426972375689109487957079191661495246408252272978579031024562050125070406028630190,51428049989281900406844424304530653689496673224935997215283378,720816173827901250463520160385165748703319391294564555413905479859,3723874771756197649870732564660,8544930098479852669727585190139254038220559058667518621293856637133344410496557014034987216279743,33055370911572644823512820195527207090622358333832811374472568183728176030170687492200284089676136535620466683474036277123276,12549958746305820222253807300753025049771534695555268461804524584602080773278671533519621398665449,37731410439174466754623754672334517448870248509952736432284070656242150028869177586380622060763107856564093458726,198447453830541955149089104275253389738022658605230806629169308363526169590151913090324801,309095714189263387098800511785358082421411309964252559817417009630291793728245103920415993513776396583815668836702573,2532112090638445651433246052033863461806866021612103997790981680062234000204250384231213487671220069192424305601269569985,2532112091390016018696904946673733379301596999558027006267526414122598947466298043008804204735980447353690663913540557311]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1315960672791272164685810307296460746953228187463550611869317838300541572792559239341126307107632509450599463760990841196809612570233623567710880598084972993716423860354456035125326856407648823582496197631311186096823577419317246237960194434154461820946304196628716026868436398966585488631526639901171559000394799655239292964729388888565769184212819366884999237621233560662231059331143763267800175573217544955355115474023860124022328689297525057528327478507022173521466388788565599746952992778900161253287532756086121351401362356974278696356653461561253847691343548846542442570346594844110247045255526173079372154500782619591764648163633319613191500834564206865794156570788427286611149082776970789339940249496517281249863297477826601688598117628071125128537427742543522218152014843752450902857381753866496319878267090861280696038642568333132900984586609320876086704187173098302474174514307291818874830256088725459614279773837543756545112732284843081857873126774802695219687162591003622843834460058232100546560014024644157129114791263675177982410660905851863107156547445723411016466717882286968045223455387124030924906701177951362899750681353852976352800103503023332400607962784886817928990450879572901446584292061853752631805774900660320859589111296039755364300562036815141374477305254484258423104180889457905626083983518848366463443410805788755844625248486036691603629614667058438060396484849344226339757225767522250053101907368682534684238726241801495143111146001977136775069932636687607157629163759145090924093395068262511364009011110954980561394429086258281115040708239739186622998721522422318471562684845048195367571298554684972236049225789666832789824690081644045664787049440442428183461547112056892229309476513896381655127546440583154384196614577183934386744736936580483671159029029888089415078335627670969207601107030596364143841766721861161430491414332713782261996665379161356590464527792636665256422620080701338075084304724949971144541699438852201950313395878364775914393361355649487151399693643852111236044041775012101529568862927510909302195257237765501034131020809623268090126570871431151331545132067029062457096695967407747616052197335340459549372198235186057700879754983303771403511058069115972464198524796958112224135067270305518089685236246279657585954909151739360369949966716257310493562526193568210367681076509642974877568700919769930214473147012680463623663923916330152719765936502513771991021868354393263763898593585805756756940471410926393421940461779769179461229323356213302805101603563552103750016434367244804297007196663298822394354862905865300342102706011281691620849667869925983583318408559575474913924076157031490105884304791983607579385396390443872164494562943821945039932515315364626732872479607746717994674263576526237230144957147822825091091178585670769922511040089964916734685919084788424115908)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [329669314667782341738987463671104936675,4605885061461244033814108431593258289733856950931918011508607678241402019833955822782834356295681231556811770,24989127060425174139433011466869756,16588297037752423025271722090214142283765347996541944418637529168728712083569695934089849083534334,367552069020084284987154700751106219007]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 178239210876048288069589663166195623923813711823046345472818015419286403641924739287822545985465419087878575439644215811042570131101016690673294825783540792053537323748406240453314389497214744014308026235997542152229814974571559168229085912167602564770897911347112187836276281226227089706237636510733058108579680225518832219771810191249103037143002437101803675992374635028597189870787916304859266847618830092689851361440370648672682678007059034890326128346365531603867266183294816694195573822332038449421274837120356780039602085193919807266539386749386051305729599518616647010692138107014900072234216050152066718170830092913093645070790159572888097831205714688132899700269964941784166078890109844445480405041372286716514915160481877190990876958505334692515238995400337566075759929809812544433520627949988675415487140696716035859431057320519998952978501029341678017365402979938126670841342421174677118838060053174337675091749366114828504301406363322687980699094971105565741330751591532900225780186822454570851887390181625205163877872331820691964351131492204688477158483276297694590334602631724784461663248755192778734967189974019876377553886893958360121722774842550505734580984066091865297284487176674911399599531339024007589189647357148524010198254007805487059575110651352409441122129413282264598852991267007005014444677939684781723754924289238290680195536578862642841068466834085930132646768208750110077787690925303101990486103368493670340035566080345004820041154324368654505531123260510196707702171350453170014267826180410420805643530142578803103208801461047211067844011604992532437495599542616701708646552200105864781036245208182878430419863491954733745988378007176589976174461842983301555843279587852935475571124513034142055809294258757042739976511325477029909121506397568628162396801154021608808163477247037252890322343633563425304940309241145448190374919149708149944734596466850128274548222797160328911704967386634928328569012414137167988196095525032733610268786857168364680886643005401474390352370697354908467730442313748098916163916358858753566761372918744907805492406372971381678921294192323785883789080542667562248908955140507267770490877460129814715865539531727775722997434764124204760740893980525286677054658175707139036436121511566339878367108516037244741097473896100012636690149057112318557888005643416638766113282357569581288541409680298058277483760350964282562093011483513037726272893340871395978626564137028699729173739263544579916836050192009098522856148920703083294182573960598209870567850094796718214358488413293845873846663592197051381211667180891127808384778767469132167446423987983912379122224321325139755103751936541533022338331419820284664669304341336074617541873072214497323162604163181353487460916089975273650321458203330986)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [329669233399487385192874699813278981120,39025792634807457667695188659084291,562241828791655765846448783153473912321027459830556397889234335722827394999262185398295209480159894805508,32536709032571321818201923099073555,359576132662478880435608991634225306873,18214307016412361626598640801659081270818382717021178059457431249180652750009260186876,8378056120748158728538619366708018340785891831356091436298321019198125517675390917640271540886781,38944732301689286518546119238098174,329669071140206928759258548982798359807,3564770762747697797655828863012426622766521176127721278183419695305608390576184582,32845106261349732001413556393092427502432051977057834859060360498731519509347617479943,40242826342710419728417925237316872,33103121026386701940972257842306313,484801835092601605047033104,329669314529129430119150407204417838353,40242826342706730253502392150007072,291121621541481087080635359723494513954,93181925644440997110082560073945126461449722240292,35569376273393449835814,3050387025087106032244505222439,30173936534542777781574422372197701350588197613863494106593774821989838840635893226796,40242687682544654317584150162840877,283144955334092169151083651287836073262,387206414702780578325985895384332394592636200804364213684118841927883112848690,3723874771755855343313703181619,4040908326202736129948345113908,38944752108731538506195392974036277,3171994949245178509166414696783751215546283403526008395177273923663058767144557878,2223426149464399612621904296621130494294954627996734905858824620591218989084319031,2223426149464399612621904296621126109299388127965090969250300213500702270649933112,319035490404365969123614758008416902457,20609424062054540505995096306523451,8378056122241039219466540171701465437051049937253339657874953547836002303511798820679214887869757,1039013190695423186334784382962412988978965025894649509504277599481771246075426931791723240768,1664287923888516361952310559238626530956073650446343489,674797388320640791332536214780368062189942015389914079964815972861197354142261551753817758783095542035572648908954947,38944752108730210232535696976911684,247184888090974438126769934678178836269768058908711066998324613290161674312038601222888774,18424843866187795447099617054153192535319566549648278452399313330716265664297931793986576215186759,4605885061461677955075612452194788811801361788786372670713533902834975965704662435108047553762270284150316393,2069001871613459167548862754852994719325547,329669314647975301553143210652663815533,163514597952944919420601222470877584752,1393932171823616306071520066909807509708147,329668097535019888836485723184371866996,2223426149464399612621904296621130494294954627996734905851570918099589619475946869,54886070819590660138750760728963004111262628451322164884506883521243520374,135596915462249939550365868251569757561,93547390278535245115858965852845037465185910529403,460610477334201814514507134,233349987609780717079502208,573443287033222370721990446592788607848421657930106771092541985255571822982107905063750121920019254746499,330331413260606753860249995571616226695,2177956703320487600371319096095207317708172,319035490404372013900430986895120407950,19554471383336483625744289860427151,249910522465864539920636754004606492048,291379607488893421475077521,87990206069471907437621025279131389719976624141161860976811411,74556833394979938611170321101523918729515456994201519498711395663372125776421500113885688193418317046445076749716,74556833394979938611170321101523918729515456994201519498711395663372125776421500113885688193418317046445076749774,562241828791655768333064839206138917302078388798372707484045302023973741682184910632216835041855113633231,68633035781917096833128480404566823191777159021213931209063250392121198818568232506890685045157240272,8378056120748158728523240508892464399614555052818769420323665598229684435867813484451255927545314,247184888090974435586792479324911223941369352745710482636488297218876791012774453524831719,60127296004071591878024887745273361433863151778524756702723235413427560497502779732224776336604186868279679229435,1113221769898109861563352875828765653294819454560613510206578260967947152150901830405926161076745333218814,3683341862126386049237889643115968787721352864543876564351011782601072158783839743]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1743123546771514293859774547907323044648020638413253986767145976084180983406970290049529227538672036440839281669932525862716591392902918851502537885192538809385662997090763772807550203870245956164436947947340672746660413232317905253025281149015319516965718615628455822456164328337913030128668820752048865148293835427506813956083982236620658055781930046198505420828116916808297682233196218376401801953410946841076997063322055370752603971401322431032803723471123210665110625150191940016494721351366674828370273113108270534380814708130970676584865042420194564809895028424450628057487638292830475613556030421401924010294084189029642024732313026372921098195994861764968524303755646505212081628022798053036881672434707526898577411725992027916129287597366947419836832510762191888071799891270315262459365314698952238112219264719637838402362328298462353554824859655952395671644409678243384245137312792315194465040999433716522047701366506032461450190798740143564176027858027070844565726974025204055501276793061063393054822750003974058963030568404048969885753049684582955676027982668579159851270750752066212774872752996632724606828266100457976790455051270372362313633452670751753133690097652968005248285571789942720902804629217211243526099790880325903067585853851154343034051475926804802828718408789563852411022019885095255886537280345986390322516815146495349633358678639292303257436633224439626276515656630831487638584527555881230296424064752515632979236227873923744331770268345251509390872476541989646154991647310705721989564952321053967052957135944784005056752937626374390872419837623739869208586550247859160088074404804996914822904754265775061746020900107260709701771285976497703088996665349117560507568273095361131298436428884657332427006335953767030155835463504890380821819874862947552671356702729496536401474058908403023827432056757074360661358805268723712074275570422423606760217135403195555542698817487971178102638820679630584837776755912596845860338518002233782804908011130847423322180658695925535210339104515956992269973646385962353583401734525859656813847761806105843048900716144231731220633838275404542792952229198361656639033444360315592734782527539897950616250272927005052090568066435241661317438270711679611669722006730993072608285738816152313502305676536381632757690904696536316931047947352212955829712241579893816952181647240124372915925192466927251563484757078726068046962705379742466403592418193314556792174277049093975216191316520634792768175217160624304125477213474256649628765083900819326487664372277752217354480521096903227174908869065992918896286810303255555601280416461598407744577100216681305124784334672791747092703911305523067915452931709951743372303750487776511217898114277762412433199478082958850477093024931656614472480153910701634404028732053838705859448309140778687866379578148595238290243176547872578847743080204986862822625847765815341699053656973017302353008908449588322837687553902917103081008190476298617771646149635609530295510067202437195537938479289189775015054184238832683772093817673757066316987533159630361377971907617716530720188035544546817008501873337440720683051804986020177556937295847821657036848177807872956405203565849354317564625149692402625422)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3249010940597035243387246954990882518545756589170261043040161274273282,135891329333265363960370224100191119786965265449293641382638947872063861346545632413683569856966925854,329669314529129426429441286899326524960,16588297037752119624068630871605338264051571039718707655959710364220571508141982052257680253361697,1022711928802265469790434632410124089943733292825721714432131174559601591325342623136814833186,40242806535670676606049064372936227,11182440457154461119139640309676874308204973321517552377380,33103121025177776121423600707837494,21410109347354536209678390002103266839872151119,3171994949245340277076350794294939740702011040863962241467312695110293464717729454,39593719908333662588642293865258812,319034273459795795980652983019463778191,1633827695785004211483898719769410411639100861350552762867903406394733284730978497282722340852,2814896166713576636550086535066603968602101,38944613459447729001544549563113462,3763488853013401885057635491831,15659852568395218549425059463962618,74556833394979938611170321101341704558168763178913605159413810828251292967079610994167418884834751314884712046587,5909976341174668252178107021856138277360302928648905957375]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 42030243227591240521457327981739246359574819292193265045739969555811463804030404130534254183121504207173194157669691490205897427933825135010300897345016943726092858789224435932457503699691686032633762869537448129687329283247476270255062931239189713705536498802793321403123298288179505458971545166211645254543897910408671366200547076624553554491011263766239489737834596247200555864980664996009084049450420645317651195915580995483437628595086031996978873703659022325983101568171945147898071572042698860528411996648179718787304304928913096928476467633947803322625526865071250507075176489362692349792078555056085537881024903704946952029721694437194325571720114370382004126645518662113025017531871804850718801510762414260541189922271766991974548177902256823047809179665492172614740766533860292953366879640663734793467332892958729441417573865910156349944989088473997674149670372325847548667893812772787055943762106087485195930046165524270650688889840511031695087860035544249732907726639614799815088559870221638388821919442046260374265217171675296392136508067662574934703638641103125592957721596845627264671271417499692369313429818810240003483637166702226293722094782906148238011577845914248218799335976265784555073656624013414678920385939308812482141128142868196369078276726166248767376821179756325867456019178939188994001804111972138660137801916729830377879032118965401945150223975714995804069583043926275422841976262872828714651514118185319838607371423153488871173664777791374888324315682712958818658169066019185732924820811682257560525575183813168031259088032635664440342786756331139628368198594551205866966536976074011503278086483602304026463352898635301721273028467813508328314108258189485824461773741245275218625095745056646689562280322958331479634104660605067930709799933301687394313009311203782174420631816861403021670906362129153823390900736876125299645558238267411606509979224831673983690925316756181420437488458678068605038827253827542336767909548763246864870173294067841590364073217000053887172884327417209292756724474903052956478813283697020634747316426800922016128916077259651247773638419173542466608098749658918915628132976223358223159394507037928845498129069300894145467048528155420071321122014673441288848782501855745286632473324263842943575124493720878691866211928559197952915177038914838928355924568446966447856386245526747767529476734674908967088031441533720519454437170170713531977000112168498304559051459729258458431859005730805779494818534503037789144006609245834104238766397104314510499371819357930577802903797427831952438067129027269688544617704120579976309654977659043160315017611426965881387561205299820993697667650064009857807043190369387533134205736684229944725668284295493621241670737691067008178396498487707590229020991089378167286161112412262941830552945251517778039663988865413926932318005687400122974145292568268473682177857144500863205792978913752936837524324877616)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [48413741483327404956665049369914151662754164959338617891201044,291384330431837043423715349,4600125158151171306689043770917444719555435721548101706807333349542867434772445032227764621647012610670264884444334137393,564484308064523388530156744531027266397576253177870063558173789402673387035061404361283988134021682438196,265862476033365629314187964871353049141,265862475865002155865751830288581271622,68633035781917096833128480404566823191777159021213931209063250392121198818568232506890685045157240944,33103031893496128165613947846893882,364892720602487060701889076130604982708,1034939118742665302120975687377053232289969153612767505180878114284545182600557505664803512757,56226864900163552518582,303082807343626236719224161600209691063,1047161334600672218638586361507509501256277963974763122684694956980671470399137525901903897016,1110982025155968731461371845491567814256647177316383701738888850149061876761433673610080517454117791179193,329669233399488594118730343239472652732,448722618596701956476454500274390461419242327607396676504315878290840558772670,60362088574054774088127,673059778151798112488490903767674458042401764728899066842040508881,111831571360652232792272718599257888988152680032840123425200940988415066010853395698769251694129816021,457054555614066244325619599110899168929287566714996850438638342403404397728657473446317427827420642457072022848924259588250510024976598362815044331758257240501353816575]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 717565437368536535579021172192086959342678946460301467989043163968014034484692338861287361529501987455602783340229827717465298094170598083581771259689814125258094794437020306591159277434432158863398156257744932429197102253522166258173816042891414392330057691486807869845169641809046504668676593998978530112631358880393811074043566222129797232136473677585369844620535692229907136482033392447247809291891653865687198344017255860125921762381544367368188014278786337160747836130441744857021215136713955604691413691810310421901809303104965415934214988667024623751815266858564801686035018769738034627368651562545654351000329664345037545187667744467488705375973166894488570278298875503185833814885118797390135812263541442254463229156716252718031472696769147945548159629460431183217337943340408455325437202212631576784793042825655507555288088298427002520055904749824440136629140565296358061814758165295409858718413430967415944113665983826014716781901885984660050607948964741791442150998560125954452860613078725160950325112660775778726346208245492636588008939656119021534247164861807458922414205474425037053542451693990389361195513980941281691728746808018700849867436119860113419784865744655571940676771051232772694320675396771779249977329524216885290002271837668797909069171143808073387755597030323523860381546343396997918985344105989813856132840150374743762291308914625234604530726901359360231573670006140839699633405856545835779483419114771730675250415295659465429026407630308490054710097678687183940657958063410100465537340014552924548299086290163035517892089730436436015303594828249893124982928249998258674993839442483806414238048971442206440316910752897180470441275400246561825747868328937285286961470404578507144955502443298602445519785375693360168576791739461254390109239532464699085306297292069761410753132746123966406688414666912645024615187519354994614668516984745116367558100531363359792642876066821204603898979440643351965229070900091716657250658744110511816962481303200007814647711196490902147817826084011366404678890040525119926573497335941863693497550075049945813436321330314419818406585003481603044728001599428052340607356198558204276002657777201790790284473961688756364807038607351169448498004808067706443975032030593493008093400721707005324832464342863955634193869890762382289186943266286770187930222425477133176531790370659545561435945832155927663181901046998603847229620431754239725635916508245829150586100533661557236677606615848541911614588886398111105121724040903952264556913738660950467463592991419027841367562712609393315863412472909090599466202958183807805463389115494705593400598181359457295545853052758434937658203897472451948948496134366896237722089102528752655555734801177241293529158344782834125590712554879333793486310292718706096776233761712420928659628270785771979337978406986268188572052780299327547934453064168783324735385685659660557838966252068178234103560548718927017945861906810072848140372)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [8807596927230666313321795073660538956850875955193429628030402180364736242967970167556370369308179637859361356,8578345653048706911443509803451531546895279236293414785022145495035509871321260192408393205523021,1075146109281087196450414437706321012169876572043920359845251985407189793312968504657301976720413823181390,36835223056044292600528628558701135,8378056126716948332321469743877416761442796351228438186493974875531122443492366113567675171054160,6863499027326018130,562241828791655768333550788053649993107324384495969263398265662809175317259776147804440540516508873368147,265862476112614344452955567487149679195,2532112090638207100689856103244305655686790349953787366342302853549439274813280672624266900484926667324423352063176581725,319034273459794587054833357395172794976,32454083900935960922952936741806689,32453915531416259787036344963310178,1377623212580365090714911987655045826486883,68547206493484546343818956672457225222649773905305838213325376980356248199008850952727639095202685547037361447524,2177967336576467142736480053501428396204646,9926828734057836227885820171849037141132198614840702543185212293226340868075206357162611055885793130763625063,1030865046789996329948438796000234475967866216825435632679605833385836420001030832252436718188,8378056126716948332334136491340696095999620208923451762198756586023310865255509673625517123805805,32454083905771664201411451020649078,4605885061461377581892717648935212390281152671948385282198026938599239983886030079154249447944376155933614714,4605885061461377581892717648935212390281125712001718131558232271584152964255356442009826907371895052323365499,562241828791667994030671449847720355840795905560147936115624456809149873737723281409938223375097815736956,4605885061461377581892717588226809508226930484443026082163292394763447943534604075041417993962669654650495613,37731410423491605150926258536733579467397850013333987132878933340092744667555443074055381681450721025522885829246,562241828791708734750198139556780964994240861771702495028383310458623978726430846023445984757672728175231,19262934328292326944910622843499016778788247564233814223396384845793903182762709416129166734591936802474692167412439254630536300518810240,562241828791672068102138362644991658079260111800818925469168829655201406136602770573372981929547824996993,4605885061461677971375381525636706414111892447526915348343381611712112558562613110491632326602158596060979842,562241828791708736242835641230508245588844339107974034027151020184677593880047558438856630234450946531971,265862476172035466486101672482417681029,40242836246227191659959081292309131,309095714189234265495604319683596309036260126111736961524741210860829405418521983001707252957211199004508080996197021,8378056120748158728555810346963541974488476469978969422042745792657589865723327420464196084671134,4605885061461377581896696781372567100611408519731395576044311729174482346193488492735599632949172640067723989,9101164750077695848131558219079110506717592273708403745968835962608110957932852739895276210317663070115177187,8378056120748158728535000863919352209678905238074569939177906332177324240376127745542925284647657,3723874771756197647671709311723,8378056120748158728555809463540009585296311678330219050583487878915641427913848359661095438361325,45516262685145087701931323194090223,4605885061461677955073623159360310070900617730585761358726911318260944180909592896962549577127587489417110256,2177945404639055260999187096408658641691378,68633035741175383327810258333442333549664401487759460678567214540073537204837790032030771467352384243,68633035741175383327862137712549137037878045022284954763156880011562520179111999820978191858537702132,68633035741175383327810245664928023205551460334318468164248591242535561119540407930349107424107012853,8378056126716948413856290442897130338077326896641640762301344149410269533566440127071669496947446,76661127549146660515480284277255752212642082428481880303199580541691180207429804179082328342695012512935402644215,1022712924298767107310227770188611788756939539601565508895321747876603749526001385160698864376,8378056126717434110722121719917806231988204938592405774448223258694566880770016359168731986895609,309095714244314077218284372098547300771386159596862264556085352924122427829075718188986159136095145733765464751973114,72151834027873618438736220808017416962539650996899331868166808675057002390968524120488521288432621323846787638011,7303061835141579907420982518833185010800339662800722574867471598395768320650590789963553426901942304858284796,171281835008673793220257887092662950499927991943918183002367894326630557518454778441204995884319294153687199883870296650742342397,9101164750077562348948278607105899572425110510859888100797357932071209669676530039338577211107485219517735678,2532112090638445691753846832645716723168314653063082428883628207818148000031311723548358303128096056258268258964959503105,1075146109281087196450232275440587791339629205840453858886102249599218875207069386991229022411227064804098,8807596927230666313322292396941412905760160756484227707113838793131189264797016608124415241064230813016630019,2582558973801097823921141169822953999170235191452786201771218746816867827693991213895798375834987236970932745985721475845,45945972389896078926859197211458682589737850894635328560809317818195942550896558082625376307503137893277908179147745438835462,309095714409443733723131483718826517778218692193646847047424153266705604517521730197064479219044599436423658198901511,82973918249295441952879464408568055091739028210717025315110738302372600509135584130865679362854565460264551031560,74556833399462162459337685249635003023027766181336164789100249080665756983958671081242197607284179396746595640074,562241828958590870075788828092864453048202548913116621577655203308515257369633910039535586260961663755020,4605885061461677971375381525614474332978165973389073143419327404848855056050716784381313630137013063462789902,11182440458981516571764857202416612634846508282979515900688,16555447803058448313456063436391888171357724199314992657664333977264818872834263455059539223126805,43833805884011015840534,32454242362096692441856261956838167,60128140033963551835538058921319141920806413884193764944926048449326331743972577647996282547620140380770650923851,9913337550499275653654848680301609561653625238318113945364814351116428411731877524121222134211421,4605885061461677971375382011370649234433903913836016600278223125634263344113605661593333968834203411531539294,5003668192487707173825504002965011146049881757565347938225625443486630815898757738731161658469520098139279646898295776144,665272821462569397272630052001048159069101122441954555559175449151162993827103986211735367574668762522565,37731410423494065908132335482632549534468277569301500170740644974287549404807663440131184027737857946737791050734,665272821462569397272630052009189790343599917432674390442598817672096039623906838370759728950225154450428,1110994602181404580989869377760091143845438805706374067307348902231703873053050820321717609883306297500671]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 9611592906214870891312137324876423180657540981299342658827155215356759134436153349756623254577519623920715931991221480039203113682077950335927014414841949366426577505435413871773233022953664415634049455190185872009110438441679151203023456486230386802263426367665386706268040287147116388739840691841720552135575868646252937173245929719043617075811491426003965589793072518269294774968706707162031720361154956798685447240511613286949956121084924480197618956868685151303764769449804617267616474672298302039552313987646769289235224391490555383333585721592777783843860533938423896078032588407013875962927708681140132550661315078287955980670820556605232996437382539378191287637707490740830193145656291513428526271890231918107250083133670788946609790919668645846560246130663332791426518017586582494371307013825267458673396115644106791362456266951911261562602833203728078139377002960265249050316747101221326938616715631870923360917315522188237076512214657016593934045894271546305966760309367240643438513509447253543282712661652999014372278151501548279471140211759581070216689447419522716178830206701279996452151736521798609369838527024515600005939865164616087748756083159119742391016642144440725273642374852781271621884852677355088313845351579736522300995021906996019781345930833707407643398477847021610046147948448650084295571458450248040273939522501316450129131583318335769145768493134900216422028580188343870102099464568451233102435436626424921800295627027915444121867331098769138540052697718866621193246119305902257820537246764982799957560882620083950812405848973550925006585913074995871681502942932818490185451157236647712472800656198448509455104994025412473910327592528445983289826649802845488663707437587087117012657471073983111215734236498846755317144747545911224666382554914320823247213695775717820413719566658926273720000574354799444202407426624930861474204607923365041635707394889287120890431028632333219800050704821637034642478210883833386736604930497177425818868388602755940623949092578258148042373548739162008815017483115596616135858135376568445144640766975937488086118924677750919065070851340948956620934332557865987343570334789844409480295867483325759011591499943487128194141959726377074966137299507261138554758665065614606331447258064282313871799044963566314224652891705212330790859129415730641953283041240177567483251265402865204640248068043087634179784916870627661316057035894576147970919476513500584679209940946713063220880021305220919560080761152971319613734016255710075698345856299855376857209839938585386036575007378543151611094780555244832526679120926797975708741259090056786338835406883802477418375902127127375398193719373104867506981479505186722038252482741463121460419850978395948607744104910701159834298370788011918114542012066544573285529070031724860284643082227976094802730844047206641767259508638433733051705555626143184242782840912927363415548553671567899177965764034200362007175312806395712441142222605699033923698714208771599743194381239644000412743489986806234267833068490462879100800745529758519564156188235892932927645331232526110876077525265024872178098029530042165859297183632002241832039356795679435765283107257108272643283494392913409009124291903469205185524578133751169260780394381729838618637615797928959151625891335846420259976005959714340683625531852)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [309095714281007814782570702099149468752275926280741079244544661841600813034686127846256170206321545016162304986817686,32454242386275208690022663064134812,309095714189234265221363580628821410198898341775263138248807038021775203770185234015750270809077160005626237278069917,32453915531415669491225988136707376,104176193823911691056968964422849002898585762223647483439527338852889787476711386887700222709111825775,679723090015365994356663188270693949245265199404837289364183108971715436199232211160922565267167573728502807850493311,6991146023366696558259857027509605340084350181689583960936817821179180696242474104077641542837995312527811981,141797514448522149454542213103979790264408735906257654625140846847435892200419481795940053320829789804060429959847388413086027309374536525285,6991146023366729933057293291729642762298509080941374628194979643878711118767596326260856569712271290798286319,2933755336391222109499836882765376613172785880683901572664807161112229090018084094815436439044204576199836104266696810065403792434687]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 343848562819222805232557606485992694823517456248818566347329305464214366442462541375583133281244787456543494305160164582487276969606523458134501340409524134783797854641101947202833305490787472383911792936277649098179982269767101455549773780650981513859717749381064437796039504833654600135056875704333325315806888451728670575880031421893524439697012036996123556440856717962994186674689082612241804563743809385419013222074825631775597259334461137469667449116006797650671831753001598619559203273530147122343317418299454406737590523367323303300154597470134647800377706822510426599476333295624740034325284371626885902902996423368672873342258480580308776969783051424513031356272490405629600055561640199055614264109592891100100769041705592116713768985777742783274483982010175224373457689281345289683589130981244387488332721462663342106713815693332192623870323232673958187788391692403471259787492104348672308245892043280574517921764133665380832078981023552725154473968790857215495008884760025096586761308397100378907023928007007563156792697330455572832974045030538525077902271977675906557095395615168529271384259363359025461334334499087877789396685385608657648485743876881023422110017774237481633818052407343436882518163642000912760313803536282556973543154937902687914960751102917750635235356309074775380592897947157748743905857715063896632397679144880472367425794117663878096740567990165786990169724841335229487221497702683799767211225781587077866559799411665256043848384216363442244496631895912389192674035455739941766220860564223440041287888329166376190455402990646848806260519936847708947958897094156401346421303747196256414490491553457976356148252636664934792492620088735734577384644449983873011698651215608496811144830717277149850769320187635156594531609173438931931906334130098789445510185082316226316727104899483440426928288388444250138163521873350687633211332413601302446321902388391828936021894918758499837578510329622620250508519168480128244150994910234622879483180382508252574664102930454420815590464677561356619067648733654976439527154503946957018723427879414319664024718137627782121835691115743592256859059509165350378713063557923113650686216450466546874671327558838898452281553945305499558579765389662102977699052594730155186971553837120980958835405083839277042935926836369043730039993971793629124395597022307097646533805337282307996028890413377280812339631474505805215214770903496110699641885903582110714209252356733727080876620625928963099739094902341692251942868898579075809067279695137043848191043008427891681312923724847932084629109806865046679064023895345432135996558151146174016220239965712760848833615481323565217111194673808587473634544312722684249601606102505269423262950763811866289532287899176341310570446901679808719955476621234164221703460484259871313104932493629005596099606949829795157343621622693302573105110)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [102809162120922308604236127915036907908144184098693678027766644371403010016554164342253185759478654939,1022711928802265469792311934412599895115465311444835380407509890038833680176069404398412998622,8378056125722301859512753955635598534152485232081778712043853807631982277656074154850326730090464,562241829092090065789028176137106136444375584947363918040199826005481703268753475661152150857516429977570,1022711928802265469791980650587953948053668443163446083185792236808169501621421603235670632433,562241829092090059820845797205255829128632795315510865137281751071485479529759493075661835111389867386868,1512275600116579509625610604352414276451222056190066605241239126944136978278628493158172133561744574676584308076173357952046493455121218051090431]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 5622345315343634511158780185346143027425868823225990132532570955058409621114409255054383989897477382420260768818192332838916284714511050665289657496751910599151888968787587878027317276409880505692077786808652621530710947885257762608021475949681387655688729042049399816482282643416841999402708230449858269679914959096681408371939459888964160941100693473558205178061931539758074259077209628556254929785393271914778019915016942450414913622615849241241521640515503724013353998843073931037731550842462891623691418811104071754847820389894375436963679151453393352857240560699015056769762393385721264282908777741797079948541184647577302464405271997833495860651448312201073101169424318768715361477236255535745939166892376351199350086982412998615070746838131351623516814442447347546754791032936581000228148868889999149520224602107790546642551930412554536070590859984018840047550559397727652576969716311237295557985866251193160689507604809340126480157648559161092699885296603005362325041450570734619406342199516333485700090234649522622410175618469886033567155181332261079133778960927441563203247620822425403221839580885142949567497067830478647117111891262657942044266848374854064862507778034404881143157497260065385256685221885610399093186857623458012413964561976506922063931889823743827115949194047725662025054845815914737163201882710705226903992860029959442859549356641483932461104252869883743225711297871582864696110206595533629375356352814938844087257486980094590663835005098414289890084131173846343319587234897532342457724976805043954181133457298225223920568175221824227878428948236790864438953849766289059321266278289907239380574810213495442914390424212407987861595532583154673463839439005752540365171170016075155940218447388487115028890102031694805864183773802084317036202711835260731775336372169514399093484506723887055895370900491966003427735678219133868612582218253693886743476004123884711153623200356524569127206041317587255204444357034599422822959717166106967285569716036016990744595304426167256438499753189591918750468869113286725349815327666368907099623667636952276160245436763952438832001596292149298765444736379800850071812811409225080075093081537710979463757838488990031453214345923097541306556670149052933264317147332390743690307604307050174116006853754247399753226435988691267206657642672472096477553800415771917642385143485108802014609430718282297290341415008805569562813583571941870366312055908538385336375699666018797804965587764015512767775651155784886187925071522683182066593534268765540651287013923973640517662911364661197648989133783552937709130684812441716392951425598134467668854481480489112816256476979602485571729123910303419174838724838909977671386984365157941131575471144836898221608640021532665220919161709654395576505212375279127480419681945559550321183569783697402449030827954651018389367107666731627797184909240532666158731026936766062995968136050209707539646411343875979497395336961307583942132991982007477068517859975558496127255669619183143256786823025656325991886389393162764625)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [124842764746370296605277665089126475823209630471889857718766012519482320782458923637647392]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 33 s12 10240 (Replay.Compact.unpack 33 10240 65154276123883108524454724109204204325400472414107410371637035221809666678059951831599370595408010288464405072996349890424712802147856719838336615942740978634272709658807948)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3622036698481843243634366528858174968534061021435312002129441526319912386568 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))) 10272
  rw [show get s13 10272 = 3622036698481843243634366528858174968534061021435312002129441526319912386568 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3622036698481843243634366528858174968534061021435312002129441526319912386568)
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
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b96 : f 96 = true)
    (b106 : f 106 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 252 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3622036698481843243634366528858174968534061021435312002129441526319912386568 < 2^252 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 252, (3622036698481843243634366528858174968534061021435312002129441526319912386568 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=27 ∨ z.val=54 ∨ z.val=65 ∨ z.val=76 ∨ z.val=78 ∨ z.val=85 ∨ z.val=96 ∨ z.val=99 ∨ z.val=112 ∨ z.val=121 ∨ z.val=123 ∨ z.val=126 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=193 ∨ z.val=212 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b13,b27,b32,b38,b39,b42,b48,b49,b56,b60,b61,b63,b65,b76,b77,b96,b106,b113,b120,b125] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j11.mpr trivial)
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
  have b76 : total t p u 76 = true := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b96 : total t p u 96 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 1) (portPin (p:=p) (d:=u) (t:=t) hp 31 1 (incl (by decide)) (by decide))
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
  exact block27 (total t p u) result b1 b8 b13 b27 b32 b38 b39 b42 b48 b49 b56 b60 b61 b63 b65 b76 b77 b96 b106 b113 b120 b125

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 8246941245443))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 40133315338247) (leaf 40133852209159)))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 40133852209157)) (.fork (leaf 40133852274697) (leaf 653673445696395303623195672580))) (.fork (.fork (leaf 44535120011273) (leaf 4227337)) (.fork (leaf 4374793) (leaf 14844279480323))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 24740152582149))) (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 25840603766799)) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 61028197326863)) (.fork (leaf 4210959) (leaf 4260111))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342031) (.fork (leaf 79716807745545) (leaf 79717881618449))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652376172523805573128)))) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (leaf 4292881))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 46732801155093) (leaf 683387635040034771392100712452))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 24, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342037) (.fork (leaf 688339999733882083300511727622) (leaf 65426780774423))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 84116465000473) (leaf 84118612484121)))) (.fork (.fork (.fork (leaf 53332286906393) (leaf 85216110829595)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374811) (.fork (leaf 703197093815532109814848192524) (leaf 4325661))) (.fork (.fork (leaf 34636831121435) (leaf 52229017165851)) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (.fork (leaf 708149458509379421723259224078) (leaf 4342047)) (.fork (leaf 35736342749201) (leaf 53330676293663))) (.fork (.fork (leaf 35736342732817) (leaf 53330676293661)) (.fork (leaf 53328528744465) (leaf 53330676293657))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53330676293649) (.fork (leaf 713101823203087120943374598160) (leaf 70925010083873))) (.fork (.fork (leaf 4342049) (leaf 54428443107331)) (.fork (leaf 54429248413699) (leaf 55528894341157)))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 4210983)) (.fork (leaf 4260135) (leaf 4358439))) (.fork (.fork (leaf 95111849812011) (leaf 95111044505637)) (.fork (leaf 95111849844781) (leaf 95111044505613))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (leaf 4243757) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 4358447) (leaf 35737416622125))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (leaf 31339772813363)))) (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141591779518863261732) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 66528305684533) (leaf 4243765)) (.fork (leaf 4374837) (leaf 767577834835439090877182820374))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 767558489956262898957153517590)) (.fork (leaf 35738356228151) (leaf 66528439902263)))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4358455) (leaf 35737953558581))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (leaf 66524279136281))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 59] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897))) (.fork (.fork (leaf 66524816023577) (leaf 70926620696633)) (.fork (leaf 34638576115739) (leaf 67624193450011)))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 33539064504365) (leaf 68723570860077))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723570810925))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 69823216705591))) (.fork (.fork (leaf 69823216672815) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 46734412161093))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734143692805))) (.fork (.fork (leaf 55531042086981) (leaf 44535388905541)) (.fork (leaf 51132995575877) (leaf 47834058006599)))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))) (.fork (.fork (leaf 4211015) (leaf 4276551)) (.fork (leaf 48933166964805) (leaf 57729259987013))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48933166948361) (.fork (leaf 57729259970569) (leaf 57730333745161))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 66527500640329) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 50033081294923) (leaf 58829174317131))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4211019) (leaf 4292939))) (.fork (.fork (leaf 4309323) (leaf 4391243)) (.fork (leaf 51132458688581) (leaf 822053845287203943693542785036)))) (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)) (.fork (leaf 4227405) (leaf 4243789))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 61029271330891) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847))) (.fork (.fork (leaf 62129856716879) (leaf 69826438225999)) (.fork (leaf 4211023) (leaf 4342095))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 53331750412365) (leaf 62127843434573))) (.fork (.fork (leaf 44535523155985) (leaf 53331750412361)) (.fork (leaf 53331750395977) (leaf 62127843418185)))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62127843418129))) (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62127843385361) (leaf 62128917192721))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (.fork (leaf 4276563) (leaf 64327403610133))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863303177095435342177665044)) (.fork (leaf 53332555800661) (leaf 66528305946709)))) (.fork (.fork (.fork (leaf 4276565) (leaf 4342101)) (.fork (leaf 52232641470535) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 4211031) (leaf 53332287348809)) (.fork (leaf 66526963769431) (leaf 66526426882121))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 58, 10] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 52233044189211) (leaf 51133398212635))) (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626341195803) (leaf 67626072694811))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67626072629275) (.fork (leaf 53332555817045) (leaf 53332555817037))) (.fork (.fork (leaf 68725987057755) (leaf 51133398294605)) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725718556749))) (.fork (.fork (leaf 53332690034767) (leaf 69825498701915)) (.fork (leaf 53332690001999) (leaf 69825498701911))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (.fork (leaf 69825364418639) (leaf 70927023611999)) (.fork (leaf 53332555800609) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4292961))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867))) (.fork (.fork (leaf 4391265) (leaf 124802288115811)) (.fork (leaf 124801482776611) (leaf 876496006111077417330701516834)))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4309347))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 59930430972003) (leaf 64328477483107))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 881482221023039860632889884708)) (.fork (leaf 4243813) (leaf 4358501))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 62129454243913) (leaf 66527500755017)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (leaf 67627415068771))) (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 58830516477995) (leaf 59930564993069))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 62129856929871) (leaf 62129856929839)))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324303)) (.fork (leaf 69826438291535) (leaf 70927023743087))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (leaf 67627817787491))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64329148555347) (.fork (leaf 68727597867123) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727597867109)) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 68727329169461))) (.fork (.fork (leaf 921101138278638931019851006004) (leaf 921101138131064978430174593076)) (.fork (leaf 4243829) (leaf 4325749))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377399)) (.fork (leaf 69827109511271) (leaf 69827109511223))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975260727) (leaf 69826975162423)))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 70927023808631)) (.fork (leaf 66528306077785) (leaf 66528306077753))) (.fork (.fork (leaf 66528305946681) (leaf 66527500640313)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 44, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (leaf 4391289))) (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (leaf 137997098901619))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727732002907) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 137997233119347)))) (.fork (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (.fork (leaf 137997233119291) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (leaf 4268551))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292989) (.fork (leaf 4358525) (leaf 4391293))) (.fork (.fork (leaf 69826975227967) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (leaf 4235779)))) (.fork (.fork (.fork (leaf 4260223) (leaf 4292991)) (.fork (leaf 4358527) (leaf 70927023841377))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023808577))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889590881))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 74225961426947))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473219) (.fork (leaf 4538755) (leaf 4571523))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4505989) (leaf 4538757)))) (.fork (.fork (.fork (leaf 4571525) (leaf 83022725570691)) (.fork (leaf 91818818592899) (leaf 91819355463811))) (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4407687)) (.fork (leaf 84122371432583) (leaf 92918464454791))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 92919001325703) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 88520954880137) (leaf 85221614641283)))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113810124972175))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 114912857825423) (leaf 4407695)) (.fork (leaf 88520417992845) (leaf 114908697059469)))) (.fork (.fork (.fork (leaf 114909770817677) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (leaf 4424081))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 86321931657349)) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 101716973527189) (leaf 119311307055253))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118208171548823) (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878))) (.fork (.fork (leaf 119311441272983) (leaf 4407703)) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)))) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4538777) (leaf 4571545))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 87421711769627) (.fork (leaf 102814874558491) (leaf 102815008776219))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4571547)))) (.fork (.fork (.fork (leaf 121506840682651) (leaf 121506572230805)) (.fork (leaf 1020129090227928585098253926428) (leaf 4522397))) (.fork (.fork (leaf 87421577519247) (leaf 88521357598865)) (.fork (leaf 88521223381137) (leaf 124805778268291))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124806046703747) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 99517413499013) (leaf 96218610196615)) (.fork (leaf 1044890913106887354177939357734) (leaf 4407719)))) (.fork (.fork (.fork (leaf 4456871) (leaf 128105521160359)) (.fork (leaf 128104447402121) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (leaf 4473257))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (leaf 4407723))) (.fork (.fork (leaf 97318390292525) (leaf 95119232573485)) (.fork (leaf 97318390046765) (leaf 95118829920301)))) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493))) (.fork (.fork (leaf 4506029) (leaf 96218744414351)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 4407727))) (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (leaf 1079557465668652625654730358836))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079540540559590555808458506292)) (.fork (leaf 4424117) (leaf 4440501))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4555189))) (.fork (.fork (leaf 4571573) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614280857)))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 103916399665325) (leaf 103915996946589))) (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 4596271) (leaf 124807791796355))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1119166712108040133912984830020) (.fork (leaf 4473285) (leaf 118211393151111))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 4407759)) (.fork (leaf 132505178595473) (leaf 1148880900271092483464258715728)))) (.fork (.fork (.fork (leaf 4538833) (leaf 120410953392339)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 136903762026649) (leaf 1168690358751333830316596461656))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473305) (.fork (leaf 138003542139035) (leaf 139103053717661))) (.fork (.fork (leaf 1178586625400023222798062420060) (leaf 4440541)) (.fork (leaf 4563499) (leaf 129208120270947)))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (leaf 128108474425541))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128108608643239) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 1208304440598833875863278780520)) (.fork (leaf 4424169) (leaf 4555241))) (.fork (.fork (leaf 4588009) (leaf 139104127639725)) (.fork (leaf 139104396091565) (leaf 139104127590573))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507191861423) (.fork (leaf 132507192074449) (leaf 141303419363537))) (.fork (.fork (leaf 141303419314385) (leaf 1228113899115955198962762645616)) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (.fork (leaf 4489713) (leaf 4530727)) (.fork (leaf 4555249) (leaf 4588017))) (.fork (.fork (leaf 134706483716275) (leaf 139104664576181)) (.fork (leaf 139104933028021) (leaf 136905641074869))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 1238016210762704572061983604852))) (.fork (.fork (leaf 4473333) (leaf 4497955)) (.fork (leaf 139105067229403) (leaf 139105067229307)))) (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (leaf 139105067245789))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4522493))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4432411)) (.fork (leaf 141304224751857) (leaf 1267728283084220674326203465856))) (.fork (.fork (leaf 4424193) (leaf 4489729)) (.fork (leaf 4588033) (leaf 1089541)))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1302559))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 1368103) (leaf 1400875))) (.fork (.fork (leaf 1515577) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1679437))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069))) (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1957999) (leaf 1974385)))) (.fork (.fork (.fork (leaf 2007157) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 137998441078801) (leaf 99516070404121)) (.fork (leaf 9664815120) (leaf 11677319179))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 25 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 13825064971))) (.fork (.fork (leaf 14227767307) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 16107044875)))) (.fork (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 9866182672))) (.fork (.fork (leaf 100065222246416) (leaf 123154966773776)) (.fork (leaf 131951059927056) (leaf 136349106503696))))) :=
  ⟨⟨⟨(jointC h 4 0 26 0 (by decide)),⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 0 47 0 (by decide))⟩,⟨(jointC h 4 1 47 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩,⟨(jointC h 4 1 59 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩,⟨⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 47 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 15033589856)) (.fork (leaf 16107331696) (leaf 16644202616)))) (.fork (.fork (.fork (leaf 16912638076) (leaf 12214255651)) (.fork (leaf 13825064995) (leaf 15033172003))) (.fork (.fork (leaf 15033720928) (leaf 16107044899)) (.fork (leaf 16107462768) (leaf 16643981347))))) :=
  ⟨⟨⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 47 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩,⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 47 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩,⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16644333688) (.fork (leaf 100067235512366) (leaf 13087653934))) (.fork (.fork (leaf 123156980039726) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 100067638165556)))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 131953475846196)) (.fork (leaf 136351522422836) (leaf 12214362166))) (.fork (.fork (leaf 13087719478) (leaf 113261912113206)) (.fork (leaf 116560447045686) (leaf 117659958689846))))) :=
  ⟨⟨⟨(jointC h 16 1 59 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 22 0 47 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 59 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 25 0 47 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 25 0 59 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123157516910646) (.fork (leaf 131953610063926) (leaf 136351656640566))) (.fork (.fork (leaf 138550679928886) (leaf 15033172035)) (.fork (leaf 15033983072) (leaf 16107044931)))) (.fork (.fork (.fork (leaf 16107724912) (leaf 16643981379)) (.fork (leaf 16644595832) (leaf 116562057658446))) (.fork (.fork (leaf 123159127523406) (leaf 131955220676686)) (.fork (leaf 136353267253326) (leaf 123159530176596))))) :=
  ⟨⟨⟨(jointC h 26 0 47 0 (by decide)),⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 61 0 (by decide)),(jointC h 32 0 47 0 (by decide))⟩,⟨(jointC h 32 1 47 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩,⟨(jointC h 32 1 59 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 47 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩,⟨(jointC h 38 0 59 0 (by decide)),(jointC h 41 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 131955757547606))) (.fork (.fork (leaf 136353804124246) (leaf 131956428636256)) (.fork (leaf 136354475212896) (leaf 138553498501216)))) (.fork (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (leaf 2629643))) (.fork (.fork (leaf 2727947) (leaf 2744331)) (.fork (leaf 2891787) (leaf 3022859))))) :=
  ⟨⟨⟨(jointC h 41 0 55 0 (by decide)),⟨(jointC h 41 0 59 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 42 0 59 0 (by decide)),(jointC h 47 0 55 0 (by decide))⟩,⟨(jointC h 47 0 59 0 (by decide)),(jointC h 47 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩,⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 38 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3022987) (leaf 3088395)) (.fork (leaf 3285003) (leaf 3285131))) (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3514507) (leaf 3530763)))) (.fork (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3842059) (leaf 4071435))) (.fork (.fork (leaf 4071563) (leaf 24764350480)) (.fork (leaf 25301221392) (leaf 33354285072))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩,⟨(endpointC h 4 1 21 1 (by decide)),(endpointC h 4 0 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 0 41 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236563) (.fork (leaf 2629779) (leaf 2891923))) (.fork (.fork (leaf 3088531) (leaf 3350675)) (.fork (leaf 3481747) (leaf 3580051)))) (.fork (.fork (.fork (leaf 2547747) (leaf 2629667)) (.fork (leaf 2727971) (leaf 2891811))) (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3088419) (leaf 3285027))))) :=
  ⟨⟨⟨(endpointC h 8 1 7 0 (by decide)),⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 26 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩,⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285155) (.fork (leaf 3481635) (leaf 3481763))) (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 4071459) (leaf 4071587)))) (.fork (.fork (.fork (leaf 21543370798) (leaf 23690854446)) (.fork (leaf 24764596270) (leaf 25301467182))) (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 33354530862) (leaf 24764645428))))) :=
  ⟨⟨⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 0 19 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩,⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301516340) (.fork (leaf 26912129076) (leaf 27448999988))) (.fork (.fork (leaf 28522741812) (leaf 33354580020)) (.fork (leaf 18322210870) (leaf 21543436342)))) (.fork (.fork (.fork (leaf 22080307254) (leaf 22348742710)) (.fork (leaf 22482960438) (leaf 23690919990))) (.fork (.fork (leaf 24764661814) (leaf 25301532726)) (.fork (leaf 26912145462) (leaf 27449016374))))) :=
  ⟨⟨⟨(endpointC h 25 0 59 0 (by decide)),⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 37 0 (by decide))⟩,⟨(endpointC h 26 0 38 0 (by decide)),(endpointC h 26 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28522758198) (leaf 28925411382)) (.fork (leaf 29328064566) (leaf 33354596406))) (.fork (.fork (leaf 2629699) (leaf 2728003)) (.fork (leaf 2891843) (leaf 2891971)))) (.fork (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3088451) (leaf 3285187))) (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3580099) (leaf 4071619))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 22 1 (by decide))⟩,⟨(endpointC h 26 0 25 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 1 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764858446) (.fork (leaf 25301729358) (leaf 26912342094))) (.fork (.fork (leaf 20335722580) (leaf 23691165780)) (.fork (leaf 24764907604) (leaf 25301778516)))) (.fork (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 33354842196) (leaf 24764923990))) (.fork (.fork (leaf 26912407638) (leaf 28523020374)) (.fork (leaf 29328326742) (leaf 33354858582))))) :=
  ⟨⟨⟨(endpointC h 38 0 55 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 22 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩,⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩,⟨(endpointC h 42 0 25 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322554976) (.fork (leaf 21543780448) (leaf 22080651360))) (.fork (.fork (leaf 22349086816) (leaf 24765005920)) (.fork (leaf 25301876832) (leaf 26912489568)))) (.fork (.fork (.fork (leaf 28523102304) (leaf 28925755488)) (.fork (leaf 29328408672) (leaf 33354940512))) (.fork (.fork (leaf 18322686064) (leaf 20872822896)) (.fork (leaf 21543911536) (leaf 22080782448))))) :=
  ⟨⟨⟨(endpointC h 47 0 7 0 (by decide)),⟨(endpointC h 47 0 31 0 (by decide)),(endpointC h 47 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 47 0 37 0 (by decide)),(endpointC h 47 0 55 0 (by decide))⟩,⟨(endpointC h 47 0 59 0 (by decide)),(endpointC h 47 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 47 0 19 1 (by decide)),(endpointC h 47 0 22 1 (by decide))⟩,⟨(endpointC h 47 0 25 1 (by decide)),(endpointC h 47 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 26 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22349217904) (.fork (leaf 23691395184) (leaf 25302007920))) (.fork (.fork (leaf 25570443376) (leaf 25704661104)) (.fork (leaf 26107314288) (leaf 26912620656)))) (.fork (.fork (.fork (leaf 27449491568) (leaf 28523233392)) (.fork (leaf 29328539760) (leaf 31476023408))) (.fork (.fork (leaf 33355071600) (leaf 18322751608)) (.fork (leaf 20872888440) (leaf 21543977080))))) :=
  ⟨⟨⟨(endpointC h 55 0 37 0 (by decide)),⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 62 0 (by decide))⟩,⟨(endpointC h 55 0 1 1 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩,⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩,⟨(endpointC h 59 0 26 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080847992) (leaf 22349283448)) (.fork (leaf 23691460728) (leaf 24765202552))) (.fork (.fork (leaf 25570508920) (leaf 25704726648)) (.fork (leaf 26912686200) (leaf 27449557112)))) (.fork (.fork (.fork (leaf 28523298936) (leaf 28925952120)) (.fork (leaf 29328605304) (leaf 33355137144))) (.fork (.fork (leaf 34160443512) (leaf 24765235324)) (.fork (leaf 25302106236) (leaf 27449589884))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 37 0 (by decide))⟩,⟨(endpointC h 59 0 47 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 61 0 (by decide)),(endpointC h 59 0 62 0 (by decide))⟩,⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩,⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 8246941245443))))) (.fork (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 40133315338247) (leaf 40133852209159)))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 40133852209157)) (.fork (leaf 40133852274697) (leaf 653673445696395303623195672580))) (.fork (.fork (leaf 44535120011273) (leaf 4227337)) (.fork (leaf 4374793) (leaf 14844279480323)))))) (.fork (.fork (.fork (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 24740152582149))) (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 25840603766799)) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278))) (.fork (.fork (leaf 668530539777937239348428750854) (leaf 61028197326863)) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4342031) (.fork (leaf 79716807745545) (leaf 79717881618449))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652376172523805573128)))) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (leaf 4292881))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 46732801155093) (leaf 683387635040034771392100712452))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342037) (.fork (leaf 688339999733882083300511727622) (leaf 65426780774423))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 84116465000473) (leaf 84118612484121)))) (.fork (.fork (.fork (leaf 53332286906393) (leaf 85216110829595)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4374811) (.fork (leaf 703197093815532109814848192524) (leaf 4325661))) (.fork (.fork (leaf 34636831121435) (leaf 52229017165851)) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (.fork (leaf 708149458509379421723259224078) (leaf 4342047)) (.fork (leaf 35736342749201) (leaf 53330676293663))) (.fork (.fork (leaf 35736342732817) (leaf 53330676293661)) (.fork (leaf 53328528744465) (leaf 53330676293657)))))) (.fork (.fork (.fork (.fork (leaf 53330676293649) (.fork (leaf 713101823203087120943374598160) (leaf 70925010083873))) (.fork (.fork (leaf 4342049) (leaf 54428443107331)) (.fork (leaf 54429248413699) (leaf 55528894341157)))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 4210983)) (.fork (leaf 4260135) (leaf 4358439))) (.fork (.fork (leaf 95111849812011) (leaf 95111044505637)) (.fork (leaf 95111849844781) (leaf 95111044505613))))) (.fork (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (leaf 4243757) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 4358447) (leaf 35737416622125)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62125695688749) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (.fork (leaf 62125695672337) (leaf 32439284441139)) (.fork (leaf 63225610018867) (leaf 31339772813363)))) (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141591779518863261732) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 66528305684533) (leaf 4243765)) (.fork (leaf 4374837) (leaf 767577834835439090877182820374))))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 767558489956262898957153517590)) (.fork (leaf 35738356228151) (leaf 66528439902263)))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4358455) (leaf 35737953558581))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (leaf 66524279136281)))))) (.fork (.fork (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897))) (.fork (.fork (leaf 66524816023577) (leaf 70926620696633)) (.fork (leaf 34638576115739) (leaf 67624193450011)))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 33539064504365) (leaf 68723570860077))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 69823216705591))) (.fork (.fork (leaf 69823216672815) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734143692805))) (.fork (.fork (leaf 55531042086981) (leaf 44535388905541)) (.fork (leaf 51132995575877) (leaf 47834058006599)))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271))) (.fork (.fork (leaf 4211015) (leaf 4276551)) (.fork (leaf 48933166964805) (leaf 57729259987013)))))) (.fork (.fork (.fork (.fork (leaf 48933166948361) (.fork (leaf 57729259970569) (leaf 57730333745161))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 66527500640329) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 50033081294923) (leaf 58829174317131))))) (.fork (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4211019) (leaf 4292939))) (.fork (.fork (leaf 4309323) (leaf 4391243)) (.fork (leaf 51132458688581) (leaf 822053845287203943693542785036)))) (.fork (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)) (.fork (leaf 4227405) (leaf 4243789))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 61029271330891) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847))) (.fork (.fork (leaf 62129856716879) (leaf 69826438225999)) (.fork (leaf 4211023) (leaf 4342095))))) (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 53331750412365) (leaf 62127843434573))) (.fork (.fork (leaf 44535523155985) (leaf 53331750412361)) (.fork (leaf 53331750395977) (leaf 62127843418185)))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62127843418129))) (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62127843385361) (leaf 62128917192721)))))) (.fork (.fork (.fork (.fork (leaf 836910939368709853920291733522) (.fork (leaf 4276563) (leaf 64327403610133))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863303177095435342177665044)) (.fork (leaf 53332555800661) (leaf 66528305946709)))) (.fork (.fork (.fork (leaf 4276565) (leaf 4342101)) (.fork (leaf 52232641470535) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 4211031) (leaf 53332287348809)) (.fork (leaf 66526963769431) (leaf 66526426882121))))) (.fork (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 52233044189211) (leaf 51133398212635))) (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626341195803) (leaf 67626072694811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626072629275) (.fork (leaf 53332555817045) (leaf 53332555817037))) (.fork (.fork (leaf 68725987057755) (leaf 51133398294605)) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725718556749))) (.fork (.fork (leaf 53332690034767) (leaf 69825498701915)) (.fork (leaf 53332690001999) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (.fork (leaf 69825364418639) (leaf 70927023611999)) (.fork (leaf 53332555800609) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4292961)))))) (.fork (.fork (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867))) (.fork (.fork (leaf 4391265) (leaf 124802288115811)) (.fork (leaf 124801482776611) (leaf 876496006111077417330701516834)))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4309347))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 59930430972003) (leaf 64328477483107))))) (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 881482221023039860632889884708)) (.fork (leaf 4243813) (leaf 4358501))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 62129454243913) (leaf 66527500755017)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (leaf 67627415068771))) (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 58830516477995) (leaf 59930564993069)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 62129856929871) (leaf 62129856929839)))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324303)) (.fork (leaf 69826438291535) (leaf 70927023743087))))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (leaf 4227441)))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 64329148555347) (.fork (leaf 68727597867123) (leaf 66528306159701))) (.fork (.fork (leaf 66528306159669) (leaf 68727597867109)) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 68727329169461))) (.fork (.fork (leaf 921101138278638931019851006004) (leaf 921101138131064978430174593076)) (.fork (leaf 4243829) (leaf 4325749))))) (.fork (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377399)) (.fork (leaf 69827109511271) (leaf 69827109511223))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975260727) (leaf 69826975162423)))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 70927023808631)) (.fork (leaf 66528306077785) (leaf 66528306077753))) (.fork (.fork (leaf 66528305946681) (leaf 66527500640313)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (leaf 4391289))) (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (leaf 137997098901619))))) (.fork (.fork (.fork (leaf 68727732002907) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 137997233119347)))) (.fork (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (.fork (leaf 137997233119291) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (leaf 4268551)))))) (.fork (.fork (.fork (.fork (leaf 4292989) (.fork (leaf 4358525) (leaf 4391293))) (.fork (.fork (leaf 69826975227967) (leaf 945862961526514563876414799934)) (.fork (leaf 4211071) (leaf 4235779)))) (.fork (.fork (.fork (leaf 4260223) (leaf 4292991)) (.fork (leaf 4358527) (leaf 70927023841377))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023808577))))) (.fork (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889590881))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 74225961426947))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473219) (.fork (leaf 4538755) (leaf 4571523))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4505989) (leaf 4538757)))) (.fork (.fork (.fork (leaf 4571525) (leaf 83022725570691)) (.fork (leaf 91818818592899) (leaf 91819355463811))) (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4407687)) (.fork (leaf 84122371432583) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 92919001325703) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 88520954880137) (leaf 85221614641283)))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113810124972175)))))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 114912857825423) (leaf 4407695)) (.fork (leaf 88520417992845) (leaf 114908697059469)))) (.fork (.fork (.fork (leaf 114909770817677) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4571537)) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 86321931657349)) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 101716973527189) (leaf 119311307055253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118208171548823) (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878))) (.fork (.fork (leaf 119311441272983) (leaf 4407703)) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)))) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4538777) (leaf 4571545))))) (.fork (.fork (.fork (leaf 87421711769627) (.fork (leaf 102814874558491) (leaf 102815008776219))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4489627)) (.fork (leaf 4522395) (leaf 4571547)))) (.fork (.fork (.fork (leaf 121506840682651) (leaf 121506572230805)) (.fork (leaf 1020129090227928585098253926428) (leaf 4522397))) (.fork (.fork (leaf 87421577519247) (leaf 88521357598865)) (.fork (leaf 88521223381137) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 99517413499013) (leaf 96218610196615)) (.fork (leaf 1044890913106887354177939357734) (leaf 4407719)))) (.fork (.fork (.fork (leaf 4456871) (leaf 128105521160359)) (.fork (leaf 128104447402121) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (leaf 4407723))) (.fork (.fork (leaf 97318390292525) (leaf 95119232573485)) (.fork (leaf 97318390046765) (leaf 95118829920301)))) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493))) (.fork (.fork (leaf 4506029) (leaf 96218744414351)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 4407727))) (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709)))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (leaf 1079557465668652625654730358836))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079540540559590555808458506292)) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4555189))) (.fork (.fork (leaf 4571573) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614280857)))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 136901614182553)) (.fork (leaf 103916399665325) (leaf 103915996946589))) (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 4596271) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 1119166712108040133912984830020) (.fork (leaf 4473285) (leaf 118211393151111))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 4407759)) (.fork (leaf 132505178595473) (leaf 1148880900271092483464258715728)))) (.fork (.fork (.fork (leaf 4538833) (leaf 120410953392339)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 136903762026649) (leaf 1168690358751333830316596461656))))) (.fork (.fork (.fork (leaf 4473305) (.fork (leaf 138003542139035) (leaf 139103053717661))) (.fork (.fork (leaf 1178586625400023222798062420060) (leaf 4440541)) (.fork (leaf 4563499) (leaf 129208120270947)))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (leaf 128108474425541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 1208304440598833875863278780520)) (.fork (leaf 4424169) (leaf 4555241))) (.fork (.fork (leaf 4588009) (leaf 139104127639725)) (.fork (leaf 139104396091565) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 132507191861423) (.fork (leaf 132507192074449) (leaf 141303419363537))) (.fork (.fork (leaf 141303419314385) (leaf 1228113899115955198962762645616)) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (.fork (leaf 4489713) (leaf 4530727)) (.fork (leaf 4555249) (leaf 4588017))) (.fork (.fork (leaf 134706483716275) (leaf 139104664576181)) (.fork (leaf 139104933028021) (leaf 136905641074869)))))) (.fork (.fork (.fork (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 1238016210762704572061983604852))) (.fork (.fork (leaf 4473333) (leaf 4497955)) (.fork (leaf 139105067229403) (leaf 139105067229307)))) (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (leaf 139105067245789))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4522493))))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4432411)) (.fork (leaf 141304224751857) (leaf 1267728283084220674326203465856))) (.fork (.fork (leaf 4424193) (leaf 4489729)) (.fork (leaf 4588033) (leaf 1089541)))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1302559))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 1368103) (leaf 1400875))) (.fork (.fork (leaf 1515577) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893)))) (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1679437))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753))))) (.fork (.fork (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069))) (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1957999) (leaf 1974385)))) (.fork (.fork (.fork (leaf 2007157) (leaf 2039929)) (.fork (leaf 2072701) (leaf 2105473))) (.fork (.fork (leaf 137998441078801) (leaf 99516070404121)) (.fork (leaf 9664815120) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 13825064971))) (.fork (.fork (leaf 14227767307) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 16107044875)))) (.fork (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 9866182672))) (.fork (.fork (leaf 100065222246416) (leaf 123154966773776)) (.fork (leaf 131951059927056) (leaf 136349106503696))))) (.fork (.fork (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 14228283476))) (.fork (.fork (leaf 14362501206) (leaf 15033589856)) (.fork (leaf 16107331696) (leaf 16644202616)))) (.fork (.fork (.fork (leaf 16912638076) (leaf 12214255651)) (.fork (leaf 13825064995) (leaf 15033172003))) (.fork (.fork (leaf 15033720928) (leaf 16107044899)) (.fork (leaf 16107462768) (leaf 16643981347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644333688) (.fork (leaf 100067235512366) (leaf 13087653934))) (.fork (.fork (leaf 123156980039726) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 100067638165556)))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 131953475846196)) (.fork (leaf 136351522422836) (leaf 12214362166))) (.fork (.fork (leaf 13087719478) (leaf 113261912113206)) (.fork (leaf 116560447045686) (leaf 117659958689846))))) (.fork (.fork (.fork (leaf 123157516910646) (.fork (leaf 131953610063926) (leaf 136351656640566))) (.fork (.fork (leaf 138550679928886) (leaf 15033172035)) (.fork (leaf 15033983072) (leaf 16107044931)))) (.fork (.fork (.fork (leaf 16107724912) (leaf 16643981379)) (.fork (leaf 16644595832) (leaf 116562057658446))) (.fork (.fork (leaf 123159127523406) (leaf 131955220676686)) (.fork (leaf 136353267253326) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 131955757547606))) (.fork (.fork (leaf 136353804124246) (leaf 131956428636256)) (.fork (leaf 136354475212896) (leaf 138553498501216)))) (.fork (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (leaf 2629643))) (.fork (.fork (leaf 2727947) (leaf 2744331)) (.fork (leaf 2891787) (leaf 3022859))))) (.fork (.fork (.fork (.fork (leaf 3022987) (leaf 3088395)) (.fork (leaf 3285003) (leaf 3285131))) (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3514507) (leaf 3530763)))) (.fork (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3842059) (leaf 4071435))) (.fork (.fork (leaf 4071563) (leaf 24764350480)) (.fork (leaf 25301221392) (leaf 33354285072)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2236563) (.fork (leaf 2629779) (leaf 2891923))) (.fork (.fork (leaf 3088531) (leaf 3350675)) (.fork (leaf 3481747) (leaf 3580051)))) (.fork (.fork (.fork (leaf 2547747) (leaf 2629667)) (.fork (leaf 2727971) (leaf 2891811))) (.fork (.fork (leaf 3022883) (leaf 3023011)) (.fork (leaf 3088419) (leaf 3285027))))) (.fork (.fork (.fork (leaf 3285155) (.fork (leaf 3481635) (leaf 3481763))) (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 4071459) (leaf 4071587)))) (.fork (.fork (.fork (leaf 21543370798) (leaf 23690854446)) (.fork (leaf 24764596270) (leaf 25301467182))) (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 33354530862) (leaf 24764645428)))))) (.fork (.fork (.fork (.fork (leaf 25301516340) (.fork (leaf 26912129076) (leaf 27448999988))) (.fork (.fork (leaf 28522741812) (leaf 33354580020)) (.fork (leaf 18322210870) (leaf 21543436342)))) (.fork (.fork (.fork (leaf 22080307254) (leaf 22348742710)) (.fork (leaf 22482960438) (leaf 23690919990))) (.fork (.fork (leaf 24764661814) (leaf 25301532726)) (.fork (leaf 26912145462) (leaf 27449016374))))) (.fork (.fork (.fork (.fork (leaf 28522758198) (leaf 28925411382)) (.fork (leaf 29328064566) (leaf 33354596406))) (.fork (.fork (leaf 2629699) (leaf 2728003)) (.fork (leaf 2891843) (leaf 2891971)))) (.fork (.fork (.fork (leaf 3022915) (leaf 3023043)) (.fork (leaf 3088451) (leaf 3285187))) (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3580099) (leaf 4071619))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24764858446) (.fork (leaf 25301729358) (leaf 26912342094))) (.fork (.fork (leaf 20335722580) (leaf 23691165780)) (.fork (leaf 24764907604) (leaf 25301778516)))) (.fork (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 33354842196) (leaf 24764923990))) (.fork (.fork (leaf 26912407638) (leaf 28523020374)) (.fork (leaf 29328326742) (leaf 33354858582))))) (.fork (.fork (.fork (leaf 18322554976) (.fork (leaf 21543780448) (leaf 22080651360))) (.fork (.fork (leaf 22349086816) (leaf 24765005920)) (.fork (leaf 25301876832) (leaf 26912489568)))) (.fork (.fork (.fork (leaf 28523102304) (leaf 28925755488)) (.fork (leaf 29328408672) (leaf 33354940512))) (.fork (.fork (leaf 18322686064) (leaf 20872822896)) (.fork (leaf 21543911536) (leaf 22080782448)))))) (.fork (.fork (.fork (.fork (leaf 22349217904) (.fork (leaf 23691395184) (leaf 25302007920))) (.fork (.fork (leaf 25570443376) (leaf 25704661104)) (.fork (leaf 26107314288) (leaf 26912620656)))) (.fork (.fork (.fork (leaf 27449491568) (leaf 28523233392)) (.fork (leaf 29328539760) (leaf 31476023408))) (.fork (.fork (leaf 33355071600) (leaf 18322751608)) (.fork (leaf 20872888440) (leaf 21543977080))))) (.fork (.fork (.fork (.fork (leaf 22080847992) (leaf 22349283448)) (.fork (leaf 23691460728) (leaf 24765202552))) (.fork (.fork (leaf 25570508920) (leaf 25704726648)) (.fork (leaf 26912686200) (leaf 27449557112)))) (.fork (.fork (.fork (leaf 28523298936) (leaf 28925952120)) (.fork (leaf 29328605304) (leaf 33355137144))) (.fork (.fork (leaf 34160443512) (leaf 24765235324)) (.fork (leaf 25302106236) (leaf 27449589884)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35421459800942293979137,43893531317140859200334999466348547,62721974620447916003340,29856974738307892275596510602104846,29856945013238511299420266272559119,26611551472501694385986224773140499,25152079700950013291950002081042455,26611551468874179003327384360587288,2795589178279578608743152335584827031729545696354209435677,43567507215594198805125342282715167,42512821916204311943080085215842337,3763488851832612090560235606059,32886730854116157514563312765433374896712696565807,25151990491887668129870123727786033,43567269502090665129625028923592757,180786691055414826934773596026428461113,3169205089899514502266808700988,140940972094,145237708863,3644650234838908657026756776002,3644650234838908665822849798211,337644682622678749505226878858565652551,24989711405599679413259709092335689,233962301564954217193286210091148644426,42269670743487100654289191162679372,29856974738307892383682901658996813,146314006608,139865002065,3347527697054309484932488564820,146311647319,142013272152,3288099320137791868688260272220,3288099321908733349556975439965,3723878398533872701730916634720,3268289863133344097525284802657,26854801702185222375792807223038051,233962301564917945434128989302559871076,233962301564951795799709967101868380271,233962301564954213651349200758264303728,3169281252668872079474821173370,225985960004859882678661500509356691582,3169205088866370713557492830359,26936109646286007343011323707789475,43162096766047774152942870219264182,751328401830199965595201289394025873053751355124289734,220668398865760987745790957904384790728,43242750948432238402841872903016650,180786690857339584946068513693184037067,1807715528375983369304425462182405211590864,29858083935000943687662457752916221,285803329997958015855437189731939979519,30830530399284353119650688324735232,3723878398533908730527130325254,212690516010896621932307325074059301129,25962722349988821341376621411569932,244597423605431250413191978365706735889,265862475835286759219624245176182509843,2341300877963929563555027474510490168103188,25962752089563983969351706162401561,289791500535351403257753963260164870427,986041800329973693180084281199479952970280640766083632452071376696221570759973527379351343389,2911758289621937579575088451870,25962682735907564155164629111148832,115889914381432614692037133861575748073302345528581160463594073158465364947672381911372066,180786691213871151963536491380830638371,289791500822561956476607493682885169444,311059148824479106845913790120268009765,25962752089563983807211123655053609,122047429718497046194311240301905140033911867412782,42594189297145527381072347183255856,1916619174338915858696245878534242788872498,244588337076025290608459886472533020980,503902246051972883036757602648204775725307071979786278713081841318522688803125,44542568424457712653901311507501367,113278777098418822272698911679437475072252835991867,206045106198739534249954757431967027517,2753282619418823563321563877694,212692057454248473050364196373801210176,41945152189828673927506035142103361,27099339509208760423651869536489795,1807715528375983369304425462184607456072007,10544766670265815057580245487241964792448763014180277588297,4642603440866303057995864279873436279188842071253521439841400421605037012022127095290288252458165896610222412,2733473160643470340087429075277,30830530399281991810323858977591632,496665240474640620822784416085161781484477697938183743460615742318028118200658,30830530399284353119650679734309204,233962301564954213651421278145123488086,1916619174420104918231852760711298420085079,29856974723799453788243500499112281,2674044785497858175912212894042,253903155380969617994779963607809233243,24502874109260193320881697697501533,233962301564917944991317048545599983967,265862475864968302991017218532130722145,115890278676314068841547744322069973383045979568870890798950190368588863857746634731622757,26936099741556029352577140663914856,265862475865002157194043504385235358058,25962752089563983933327306921513324,1807715528375983369304425462182401990365550,253903155380969617994779963608614539631,30506011848043778158188776342065522,206045106109543777467506061348937240948,32453915510862602248077773164024182,25962752096817538833002882751959417,42837340469862738669863241236418944,43486615319706200879726026239840643,495760614777513580959103190172352126932241881544467174312303223370567342526854,499379117566179712066089783453873624052656568565268441938536272870814627828103,45110475893359959425771834543509899,45434994447018386152554990564086156,138791063949,138791326094,138792374671,138790015376,138790277521,138790801810,138791850387,138791981460,138792112533,138793685398,41944676733798531495709248820711831,41944914447302065171209562179834264,139867361689,139865788826,139867099548,42269195287456958222492404841288093,42269433000960491897992718200410526,145237447071,145236660641,145236922786,145238757795,489428234897308358608811229522118787243648323896581208208149643317533547598244,43893452030941640426186517068976549,146312958376,44218049870799285927118155486925225,140939334058,140939399595,140939727276,140939792813,42593713841115384949275560861864366,142013141423,142013206960,142014452145,42918232394773811676058716882440626,42918707850803954107855503203832243,143087669684,143086883253,143085048246,143084982711,143085179320,143085572538,143087014331,143087079868,143087276477,43242988661935772078342186262139326,144159969727,144158790080,144158527937,144160362946,147384472003,147385389508,147384996293,147386569158,147385913799,147387486664,148457951689,44867086978116139380684467528077772,149531955661,149531693518,149533790672,150605697489,150606614994,150605435347,507520748840639014143744195929726272845721759000587546339314890818769974104533,507520748840678507056809618337296992573589614362071294097560634246371019755990,42837994143311386508185462827782615,43243662144843195269887642525176280,42269611266746657269405941041074649,43163225779453746131677400647471578,42270799756893072633023721590886875,44217594224227918884573400583508444,44866631331544772338139712624660957,45191149885203199064922868645237214,45515668438861625791706024665813471,159523262527675440884594720916302336480,43893095480028267547037878207058401,44785739406633699313910045381366242,19148456740462739700920826275926499,44217990394058842542234905365320164,44867027501375695995801217406472677,25963197756440607443559670334099942,44836885471174236308491226854266339987302431764941050939594501318640046567,26936753373896771997326899487871464,29857420399139886651724736125899241,26936753373896771997313700248064490,32291636424574613711617968346075627,3169281252668908119266956415468,3169281252668872081673844429293,2852329912262680086762054226414,30830500683885788332523516058833391,30830500677841897104213320446415344,3723878398533908730527935631857,3723878398533872701730916667890,3723878398533908756916214698483,5070913132336882697304813867508,4952064843050818288247934423541,3723869935610413541557664485878,3763492480381300689683561189879,3723878398533908756920510714360,2614577723545570838075144278521,3644650234838872628229737812474,2674044787859293618926168248827,216680227991626147812073671582868935164,29856974740725743914825768683082237,3307889435804919377075756274174,4674761435005335321266385850879]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 565982069029287035135680726734959963397851184052192680979200331352504663122602138872835534436068593888437825090690853161387459114699312282759365941290056992220521219053140851587319004135267136305894932645348154749276156355852189793176751468377557299436664674363089718480539340851243549018477666805527485322439316267518295993112674914886355631969686495758548580911673125373495642519996228200799975944156229683362622775888775558604378310222661732040242979649039547163500355367941000581356411579585523985288624666459083073305150072571265282661085301625341124223539346215580844345783019171454073832068634360618161045089023908505991190317605066705070204456379088821989797363591854356662396234041681988906848092977966764945072064428406109079866750517993776169034061448159770226697777363169956109640113154691277770967990015467138277559779985359381746032411852099886145973072124345184564753399728305486644009757969964276244094038348406038188367169711644035540399139687411175116694238335799044179296898263262067230226455253348284134369131211085557201310009510667485239465984977361617682149753874678791673809683592703833195470415546184417259823093572239238558891030843718881334808285796931931602772011755037484519894017368980170600145701557909819436790563623394478245927022097313583524203768146030018813916505820693209359964964361760911327563014275401740742640754723187819866034690401067376767931366837324366811919666357635623072201026621210871804012942917098542904024959939051342169000546010395068713802866142701210695927544261955249015803242987435700290368811035180945391805709688012475956831277479483762406589318663916054872298939055381896225160653905453866776317203388096438667052586291049235040132944422008046411915193393846234931418807467168512697202815216907899768343421502972535740855727350547560165669591168510319766750799254661616095210585269808067196677398135631911161088925512049752438059498274265341981654321786632552113155692140290329752502768274997439713764189862896568330850930583444940054591452369029395574265624080738457209086053449938394040564549453105115107911270869740613044226177843257473352159236777963784904199348592848908720909973307435900799823083536308691479842146153502294113086273603989738470297684562520438071532756137340629245871825963071081122464264351754020852896530352618658639668928535822150349749294277752218892025736902455440799290609789021617854073735482191975396133067108306308755244531593375184721293706971469163625274439803009422417349830644198204284253435018573459108114324752366134535128048039724707725984125856445342647649556261058570887674698571911545614719325211332735752892769535766168479514910150135504310369365782198914387978781668756286983309872486828448564368335262989670640488639679167192794607601755174258354292096924066009302068169953150271600285870949919334063826919757546687259379802937234245613113658514727694240177426191812264046179873296760189431465719377929604770956699373167989441179954415971359571346456956420205429815621269260483294690562363028726664225291763225712915259827325877306554632628106226172484724233641243645640964476885067894878025888147309486468248073765226569277863182933665661577543274632906997785755190169894406677867894978465337653165142491904057414351209899335257436764479987493711120604661322522126666880564409992473795473243941891859083253052233380939719221680282668371825333534932107747336887501224770120838357733581733088554699722156514202280343247972764549052452288538905361139532644379656846489270031175963930218316716266692557496591919204709461269655794240307893241379851141369281386252140516702217093026014282064486834613113961635491400096802628408522978625889367719087804680320214296897973918480794820562244736908464904795955179616188475683503730190163756899750173660124915323574479291720609851453068406122673478755296931147139474474604914831452610218454084796706215596033903964503828149413406829943364796159908528694053807233142243255068810423887483075927576161924910249204677352943258542)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3248480404358026903089242706433,3248480404358026903088705835522,3684254645279851767947855532547,5031297842006212819711761977860,3288099321908733349558586053125,3288099321908679299764377227782,4833217762395335503453115126281,3684259480983130226464554357260,3169281252668908119269104423437,3307908780684086572792722690576,3248480404358026903089244672530,3248461060364195340917863092755,3248480403177309174984658391572,3248480404357900795702069694997,28559851264043388645279596993843735,28559851265248772635984480359682584,3644649025913053013600563106329,29856974723799454148540266781774364,3307929330356966659838521578015,41216391921713714539212265485668897,233962301555043439782256570371100021283,28559851265248772581947881634042404,1287202962678927056298359362745851655836206944544625189,999812544253998590460794385441513639343217746919920171,26936753373896771997313703469290029,233962301564954213651403246153889747503,353584789282056866021444330250694627890,26936753373896771997313699174060597,7602057936872654852432700430013319804888357645171176870457,29856974733472188510733840984478269,212690516020836410021178806148493480510,30506011840787713996916018015605311,30506011848043777960030392469328449,233962301564954213651421258353375973959,3961659608259324773984574411336,1677031144686099795064038543006562897465931,372204367015233805325378681560091398736,233962301564917945138891016528707686995,25962752096817538851017283140588116,26936109651121710621469840138179158,507520748840639014143744195929726272845726411623140864804868196137632940855902,2068999877609126981555367684919829447742047,26854563988681688700292493863916128,1916619174419807806578237947275339799302754,265862475865002155865607695309296112227,174443973988401363246565036099699655027577094983116954663274222181,3288099320875715681430851162726,233962301564917944991317059540984762984,34238985495089327422093531833012841,751327671079381300143742187551609514912241527158018672,253903155390880392306648525745857991282,2989205819554688886890185199009368741319283,233962301564946960096377471987784618613,25962752021863252519134941309997687,927979741990246994051872657329476851238452351249617533,30830530399283615249898732911465087,30830530399283615051696364278157952,40242836246231324307301269463536257,60628081112627028909031300791645725278866906516304046672490167993164534407,245263012109722632767888566563999060619,271182714529760371142857923549102609037,26611551472501694385977413647635092,52093929536524157817496,244591987919657471765212080543328801433,489446786912857656783169369403142804855129571024015034184611503743513824498330,507520748840678507056809618337297126372614957798042235663729919044259442758304,26449272401930184010181749831209633,236968727547448260767086522290024252662352056466834517009813836454,28559851264039846780347651235779240,37484250253796350409202511431045801,233962301555014424824607943530302182060,233962301555014424824607943539160552109,289791500574969112473386983034631885487,446104400660633770826764976,28559851264043978941085557385892539,285803329829580036330057194135986016958,25962752096817538851017280993006273,25962752096817538850997489246409412,3723877189608053087101741961929,212690515951494842859704873955001111242,1287202962679106736687261877917840783126101621098418891,353584464743682867896637870471059149517,3723878398533908730527935533775,252563705030939839788697532302248219346,353584951561122601090581810463697343188,25962682755250377395114879172907734,29856964820279139559226904380084951,26936099727048771907200412662764249,154873236647647429155663556892562297565,354245183993957794326849152608494523103,180789044280397931634582743388680098529,24502874167286566609022247913329379,25962752079892577412450068075025124,25962752096817538760938691644265190,61953216411210817156218773917202914165737519438960760891081372644133999336,212690516010925636152086164764332397289,281816538694100431234539093872640004845,233962301564917944991317048532981879535,709259271768987683215689027555214159199987235815363320289995166457,25962752021862366931282220647486205,30506011840789780320504644432990974,29857420400348812579478538015904511,233962301564954213651421278145392120577,233962301555048275485498989095393694466,30506011845625926320768148233294595,233962301564954213651187057966533350148,3724005336778040008700063388423,3169272790188170816862733472521,289792230989302851790598324310127547146,2177923469780758495919401224712934495097613,271180036964461581656105927390750479119,281811021314183953288591506791925551890,281811021314183953288591506789509632787,30505942512520360158487805540700948,3169243775968373949579543352088,3644646608061341673967591002905,25962722379007763540757770020623131,351586728002387961548005855961689461533,25962722349988821341376621411341086,265865153450081387399248813215248290593,265862394705648344612942549387177366309,265862475835275876673440246468148990761,33103002145452433817909320525550379,212690516010925636151978058582066205484,28559851227771334232054041977852717,2341300881452504015382672551962631566988079,285803573386873259675482277098955412277,28559851265248772599962280142050103,351586728002387962581041538487933834041,10128663332046335552761481088127574107260763339993691966030054058236833972391987687636252710365725607213830979,44785739436860976929011275919659845,180786691055414826935007816193742738246,22068687892318255800852101250421576,271182714549567408672370972777689912138,54455112777958980424523,817862572552187281997916993604000185004387965192093455946024915788,27422946905149826026989546490663758,484814970777868088527393615,19148456740462739592814643741037392,23853123972656866553195402505589586,26936753379942138965160792841163605,26936753379942138965160789619938134,25963197755239945819331059543708503,3644646608061449760358647894872,3169277634155644652601455579994,3169280050826692261144004301659,3723877189607836879129082041180,32453915507237153225034192329904989,30994037522091017821621812698256222,5229169955971864506967905407840,5397655544949697129464526443361,5556111869978225804651614344034,5516497788721093635854842368867,5278689975690066856800156062564,5159874335076400882013458010981,5358043881839388128300522247014,5476883707463961467058070393703,28559851265248772473837299709252457,28559851265248772599960081120138090,3248480405686318590380841636715,3723877189607836898917606003565,265862475855098636879760462186579235695,19473054507772880967357754018108272,14146762536446934823153148174250845593156235899669296918182171287435477269414891918193,993848156205877428237179536917616913653569662451258227,2285670255361600714470334411038104855907786160013186278895053246202397244562281904163816739700,719132299112914919468618842650558262229883651009164799470086820726,699386244425060446962759212459870056170090820621561841109903512439,55635704398676391727992,26773830569670458164952863059579769,43893452080509369971880380652950394,3169280052007283877461758481276,3169281252668782003083959243645,3683325576986656406785138393246060243189537471713927552775356302884127381702316926,1604372926958157698836743419768482128931013011853153151,212690516010896621932307325074059072384,25962752096817538832985289760183170,7405826668988153937402443734804555586253220656032939873155,3644649025912530536666133599109,26773880087272767395863820668867462,33103021952493062383989320865026952,233962301564954217783582002856862946185,26611551472500956498200064340235146,30506011840789337598651277476893580,26611551490636024402067829469483917,3723878398533908756912188167055,147926448130175355678900554159420169451019312239292778803213875971194295814655962127758878492299367315,218001829662727834747757170540064904089,65887010150625506511631089732596156705984235308453672570164124,8632008733587092212050453876761567855357789432715849143198,2177945404801116451703865372547618703938463,2896563935017990779398043879188531699061664,13045727517036719166927110706241671148081301497456006075297,4714346501600092891179362194338,4595523601084369933855957095331,36672854840491326993900825030857636,26936753379942138965162995085644709,25962752089563983915312908680467367,281811021304280432974074240026029593512,30830500683885788332490530710000553,26936278024267008336379222115619754,1595471651057511637145781069908116348316134054427726764,30830500683885788332508126117270447,271179955834848555524960163888471217072,26936436480592036955133001238614961,3169272794910591327533938545587,9991414494102617751018983689755499596302259127,29856974723800044570458016686969784,353584464634741726735062828236680893371,1412918410965138378109430670095694985932200525997806524,354247131343001714000621606652441072574,94768632767,271177440786321753299694849295800603584,233962301564954213651421284744609403841,2901992500205506567318049298394829180703682,25962752021863252519119547878773700,3496097431895658550305350357957,26611551483382469574447648922145734,233962301555014423791446169010584720328,33103358707245695955364507380618185,212690516010915964745403122748622672842,1547527821621671328104104065539780591699103980951016400,3169280052597579674625787302866,233962301535236399153582381987590575059,301056916859746096622605268,26611551472500808888218682208195542,70713415545545459400986645076504941791578487937767881667777498,8444846459325246287469827914487437463287354598862287713839576923342793834094548575887328355455963,73348596419527750456284,40567315194272303165123300609856477,3733735970368301969457898132447,45191149905757299415808976963671012,4061289051753091269815208631034420368320184146915629642209264899772936772084208613,168165516615469024645467097897320977383,22068687843956943137421666868925417,29938094473203659080596152629400555,311059554472671179879322269065293730796,350926332983410195683655685715863606254,25962742190887637160160638316090353,33103031852386599208192030580413427,29938936276057447151195979118973940,1132574708316795968929658889488231364563958,17201523623840541539299230637102071,253903155390880391863800549596955644920,353584464723875827563219733036420633594,212690515951475500046591039888205812731,30587587144872526675991032836920317,136647971838,92084594566335669228081474960223961753320499975167]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 12430564648226005866430829941768909229663689460926124432944975305128488060958437056318502925470098563759728806854186061393899715108571395556982156009223246601824557292913243856044715510770156680832286322220716769570738945866886150482298947435371634491040002602116474688481736702869433788882926082745202667491851049457866225783862814258125582471019126436622385906857179148072318548357845537357170992359602083337902660439544013766351951035153995567924688033733633794787802483258876409306988796991234134923561813720467390036289051224749768047364419403564286874453428347570922907065663912183250325347270892055929555662256634732836692767365339829024982845120973106314608081244139425054731587457758048758907668918934126337767099110874915756359842087587453370642246745420030375172484095538554415709506796087193227505663071555341420545134062717803384842621195372841268206708833341104055509607075283051685252950583798285390558269915228879024901848041888610944430988687022048568077650739667271496310025988107560705867540843602266358874337140894957373551933877297181658364565558801318484825950638035623044888950745135845479862488544322984682072743271459646695456856108105474481512285712688480198325817977676326030033653314831705714567055728880807945905301032241630782154397288153275386316122601565420614922672616106815131108865277869613885547000103365418908231535855939599703055435739079853213263413955895302270213481712002607233682054751449505977852858654454520924233201200702098826206000451094755798770064265720724764845846258626762015344216023389008226792084550402946132781735173343036066840709699637701173491375108877869678683920717377426017583673814302387824660173303163010941617647748925943439606280984470443765343061176521438381258154650847774363740292111028555728547983391882766741356422368867311437607513264799156292069569812654428041059880524969857003435667971648974958817581218735836848580794379351607934226942002052318696974266857456795716495190411102217225346973914749941080306445842464969363416764551027818775115763490536295982479323861055628452586143250808013191474054107182304401255337835918523812808911309876817779364166860875463197510812765353403031445312146411455720465667118483336982722418917564143801536346708916284498631474660510289095724972830495102356139858373421201131592940759368261515619982580392362283482828474684139101063146223990720258573873823623255143825358108884662281557476907990833820092791702796667521982478654016154890838212459107759829124500842079591698898588720823942256468861353166743497945470615879796678953956724565170494617605995864505369446443194661014948344667859526706575256643592262172296698527756976394654179995304434262215869574592912599954126773322361171309358363419062492143062773541983399711320780428453038731325917307782278885680949823252893761579188615781953206843315094038709028758032801193618278989427132063070059940082092025000457436645282820017022906260900307986269211606370030272848781014987819050573981244467404052103981024795951880060181077532243649820711739054967468543126408450164444000431474706659023266343575363497938437518115400632110225173942633809890619471877697877588197906343021076624367559387633524951983187632827198623482868546338711156938478022319294636937452570505597022211364675432593699518031207074006623166462318659622810806164807061014325822540525397015940745121567674613461468012608480817368158262086403464065853999127170042971960548169031253878781524912732593899790356161553319911916925296154877208184820867645242370865973153366081112193835074293005444646797549100587595149094822516763191300956367280288899530410462823646594051509793508946227908976235620445294177414118540956692147366501009493800780803509677641633933481269974849368599503525848691722778994500314562078706007160724085963529004290538460870868242411657214308287384607822639219427934927898221667312951375125371137863986479286959564055886879378117383476850917648378907306913995263375698820726290156183361888003287207826302069596858797079596611765547649969461564608083012763509170082396809386776240382733847834943121909789136985429299061362425477240290190764454827937350806564206877719830485254974743878666052570650156454612700218)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3268295909090913988742438032386,3763488853013203693685460866052,34400759436557670040780546606633989,25963197755236404044468907309569030,28559851264043978941072362708145161,28559851261625537006028346532828171,9991414488785381249325662952131198711021704206,1053712003611705592291315170503120633263531596153525263,1547544265968238615454733195350015801673767667168810000,1236409098150187445405454234390572790257383564726203819267035989487351567251218334340687314575709844182034,54885828152100091979469024919733820902044288662766084656534097192680952851,148883677931155638797698606565929522196,1053712003611705592289367989842019877606408576895554581,28559851264043388645262002928751639,11419359161535729140109969975728502133705282604,25962742186043669632255315518952494,426761587546799704031466549,26694028038038880557350242817053752,220665883629064880959728941110247461946,26611719850481367213785215750378555,221991379800125964548475226141070136380,271179956122050645967460099145922778175,3496198979155406643385023730754,81849667535685986160247000994390117360796541490253,148890817963349795926055152640149034062,25151990502776707549752960349836369,25962742186043669560208717403034706,1069699889406013868998261838938,9991414494102374362094068463009369012697044074,26936278010966315509361283783070830,134831242798593198850035110392935510854925107663996,1796763348301050979183616621874892530357373,271180037271496099726842235054797362304,30587141479201287246537743823049857,271177440786321753299694869087009903747,54885828152097279837885583913919018770642879120987825129869885857208898692,3831672420585703273945420019742591548696688969573855614466540440085778290398532751,233962301535236399153582388585734083731,23853213104339695100575195242534036,212690516020836410021160787351937488038,85142462099391946051039478109669125105447800837293,3169243775968500065764688532660,233962301564954213651403263748224849077,121318909317378671503323434323914412153728417141943,28559851256786291736534893338334396,4061287241286989579714515911149262575810867459940156115385642919043606062105531583,25513157709174282682218376104739414928141933905928956340704453,4745496987225780777079217940127560882214379240676041065312107825829064,233962301564951795799818077683256169674,233962301564917945434092967101806712011,25962752060549764190503218990453965,30506011840787713978870835596465358,290370052970161854091564477485846026588871671232435408,1017796326450663813898155357799849828476367701811500243,26936753373896624423361110571652309,233962301535207383605547890398465103063,25962742157029449979516414812230879,25963197755239946611986586878252260,244591987919674398055266631612733232358,11240844301611618117876314644728884101297640696,233962301564954213651403263746077136123,353584464723875827563219691251489117436,220665883688493256400344882080453661949,200727545634010967032489831789606671615,121319354978374359577964099074269142554329829446913,5268819102129108300886286177538,29856964820278696837386727805326597,253903155380969617552058105838779995398,26936258217225494326579274665301256,18057427750265546340109535241815332880542681929378757995258523703481556944399000778847630073271563,252563705030939839641123597313348867342,366887454814187672286943430155610658064,233962301564954213651421278145123620113,3268310416200443119517873313043,206045106198705684326987529014492206356,2177973983284185192088931905767614252422423,18324426129755660107819606666274763401976563035229365694111182922816941593403046179019573615662361,999835197529377226767916344217205277752262917137765659,3248500954916242623680628397341,30181414054132545665014438540481822,30506011840787566422932642013615392,30831689114788491792050864470267169,42269740065711301152138375696880931,3288098111949878052395382510890,3248480405686282557185776162091,271180036964472463021806510518880179501,2221528797427796945896215346076442461738286,26611551483382321892399853842044210,30994037522089836995798518816281910,993848156205877428237341806108847068824440280237315385,5229203814308006351021962564922,37484250253796350409202520289416511,4061287240513872600000971278174408728001150075436021390076717061525061608085558592,48149723717633506108271177385436606708498636376181181562902842621967111489,999812545012223927210835572253728060613262038123255106,721437044499517903021959628970702650524019749889152323,38875111144898976246600842252504639410516859709134157397911123156399134033,212690516020800142246590349681066218835,30505942512518736718875538816243029,3169277632975053031883506980183,25962603507745049926866827702441305,3169263123504034410500541158746,30505942508891959097928450569901405,29856945013238510939116907483534686,10393366955491774978988580613458880780283942246,28559851264039846654222670534546792,745385210328822078240294245746908517537668172579509609,30506001937267399876005604162704747,1643332912029678093537122084878027135167694210394133869,9244683632517825753502181999543761414849175697079398897015,26611551472500956390102677898499449,4745496987225780777079217940116668523240541618810548701288535402059130,1921983935365441812475122746504782826018172,200602340649638467309850074452056441200032125425024,659894135049351501951039952078493644050505159846355924389536896385,659894135049351501951039952078494536526045322091269789064558450050,658248630492108121236626744998547751651097636356383926083893335427,447624047154915922513048867621614505332120624383865568702805316996,80352616026868667143142913207830446947651339744419016503465349,6670118080897866503155709810028618783907048898492497139078,447624047154915921050432100442744152146612421710326076391811192199,658248630492108121236760549469738773130670021452656424674918929800,658248630492108121236760549457775721168605778596522161132395828617,658248630492108121236760549469738935429560931923151985049701193098,658248630492030297005011238109392568713985814102106445316742452619,6670118080897866503155709809672087215708683055312778040716,658248630492108121236715969763396343388345504919504008937243940237,658248630492105128081273491309372162970196875339390493209873880462,5392385946836005992300781740019973735859388341127764919818236209927567,54641607318715322393851574762456370863132837723389701709370768,5392372780990712190073358701739199946050727077000759017648573622261137,54641607318715322393851574760833738471085531589122279275369874,33184131783868959159153752777823635,658248630492108130371413413514319010885357209452089958847906059668,6670118080897866503155709809672087215708683055312778007957,658248630492108121236760549465086637444313726367988660338719987094,28559851264039846546127481236919703,28559851264043978941092154455791000,28559851261624356414445013590611353,28559851264043388645290591843030426,34059140911126147426222777531118763326224478483396563379313638521737012089552051377564,23417018429817574859929215950000493104684176797,3186960172374799602162145090817309932574846171764000260189290516575952690894869920,3186960172374799602167368007287022049527682186950368518205806129606510959911245217,128627042768862818833238919750180588479811298989474,7602010046388251346548968652300633465540619957452421666212,4475537111060823755150515471145089051663203014889661388726815812588966,5516497791230301218431796680105,658248630492030296639814283750878972715496352937011568812759717290,28559851264043978941089954895533483,8117961297425506150282801121962150571137930668,21294430418506025786934206514259845258726553107556761010804141,194385427414638031679541371719454257294722452231598,279012482343951732095497169137389479633909843285760469579198183259518536177479235515717039,9078894272840294888014694705529620781120060213711092156789740423870148475014706589862972105004464,788464523548470189811699280245775077652188993252443195790789751019460793655079264893898405656192906007985,1921986594145951935965295767297415696192950,2009098880077712182611919666799948358325689,5392385946836005992300781650795208886780853455730933143476250442470843,81849756760440198737547447739416320406693246768575,3288119874385482509203531797952,362233777773610000429938653224065439169,383165177276809993276484897764767451085621018440603079,769331915013349874306257248255922970782218640906687944,233962301564946960096503588171320628683,6969853816980220517797057115738098156483011480228276784809122610648532,18724210731922233149290854022073265309296822810660183613004089608689091482350524838798643075487189,26936278010966315509361283783235030,6848247750033322856155965886353614842582601363727868197498349499618775,42269740080219444293412437196150236,13070103765463135331502226938910752933639117512372444567005,269076155985741688854099955482242487428173957450439530621866286233363739397076747519792607,30506011840787271275027462660724192,3723878398533854619153827796449,141363628528668025289001675053540389545571326852565045523630347490923418814398815284060676545684018687]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 593583021327040497228675149314142995792628652788966870084987870175227932961946480118343753448300036331973794657411769148144146697004608872158089544357860964171628207963520798543940401563498471239086417129670211962410301827211258245964668710847561657043220805501642486783806478607352093511317477983681122938705893303911858247130428950346629050167166890763456173332481510109277682508422466532616139481752426620967318017603679313214480811718545597829247357265415706421986985681864462186235664952310887860071123544504175217878962142805371282398195112895959502824269572780950433414770716424692780630954611267367735519769010819105242594055794116897201995379359370017210106301310144790798639707676370888936998905464541731611836518531652927694167026953881310977496437300005243516047172906898577151485110166533669942207644475144109880217911951304051900400449641563433103818351842300753931409529372526798593630886276035569204563207043944537392836867668605008202570678671087635486655037302494940462278835576142359289450055121611221291474557737428545050973010719026830007579084104335963707834086131472749839065103110127577585169352697159681350787331499324048854964507404406071746676840351460312004441421510883620660852489171272544587512955102032925820756834830729866083920233861974702243997388371249861154394855526665204568529557347518868230916971773790073339700038035437331221725279801146645911626654214834355813415272568589222478548544450488804129728952230740204727159014669275835663122785812664322247646002728064492983517655374104123050148240746080324179158866738568313795437720851131892564946907731411864943801066287209717528287805499949189083819836550365908518269152586563361726288285343289269847175571713901834927067331055568392316729069260938696979335722728477089099683135351211455747450859253606341009918268610462271600915134529617448171903601631113986387911839328582052664663280315780638618887684293280152931945324415418646207650898465378032673813963029757561779882706806145723767034988766764322129887722356028811233399925527544365795338700975496143027570661724032982784952377836088276196774534193230455288830459040424286911144226391847277535670407812265276052436760665622941850500877645180992432398086848162099071077420128447641726091760374673999412525560195444450083878313735860020920852343350863123088424152464585556144520354198926686636344943824887787207262461868079289659139770508736244834584949461391092485702470869048673026289063321130635685616881000269057922714144670688693738656835254617127612249902297261896408878415489497967691575686237187692297123123034598059291232106758259442954549585865111721962790007677835620345203147020797080519457371528288914392987591806725656606817708612877456168037119635308192503805985719702710118635848579361471989157935820604105713511251596608484539290151289179525580315219503185300989549398165293727745438618044119312211414527356689088704300821750512749432176482005830683013230993828732501310444655318693943708683577365873325589072998976323660162040307030775983210252072652681735106077667250212405744874233708941565610976516011895487708226482553172451750234222032777457941980294989562122978980460397444779364485417183370820677245461269413542140781551956799309004632760835889129233928181981046777945740455825158605529712806431298713238711550364125782656921228810504307544723936873641285604976400195729123562897171570905391561289684744214922588260150142479797228285781485377450997714022384865023187260276630087871227708014180385065324997852587894295357487867797904046317350972916744425041201339618801544857056426527954206235323415348315850113557042082889774849380473880890685218719878048929698797671948710678985122023971201253155401668354704609548193876555227623738665206787327930134744002106046721824810444419333714938086817186540017616686632)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [30506011840787566422932644429534731,285803329690930751487426788797674100237,121319355060043456867103959883122723962839407629840,4327484508529128857639683715888879172546465460972710694982137470359066,28559851261621994870869425868543516,233962301564917945138746848550918657566,28559851264043978941072362707916320,87784704481556997005446636065742005079210269950302573418681890,1916619174176656606045991485160230864557603,1860294924033999712171555691778440674545115466414880730356911345447501884716848679,233962301564954213651295157563810944560,289791906777763158809924283651164083766,1791401252708170664266700234700791609726520,233962301564917944548451068987665454707,402582038136814802204464969,5713813909653025332291532202258558449726537960614556505955,1069676919372557115727129188196,346273710737157687651634685515381774181,3950110550589082400585709611134929748967876972461739674871969184208516978439198566,1022707950216463109872936898025310226244052915617049383868768923761222333753812601469386463087,25802931519796998573355392626864690256700124038767065189682568196239950408925289289585,697487049830472816289746589700724209429009578419722098,733408204009422025555485746825586095353009307076958067,25804035713159965620614699059718172604555791498772851000757387423135602101914375296885,80352616026868667143159246761442681704458524574702338956498823,697487049518213374870380619197042465642184628401969032,29856974723799454148540271345178549,68632768742795393522963485197719980435815300725456209045387231371377501673370360365095177239439087605,8000511626433770083231368094776770462176256016326649027190075690804983345608769212823817197852152758427719679]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 32892810400433382156957134984349874262537133962752562108176109194075662155297159118057507979919897803209131575552423773562577655411373358367476464543075130413855306124544195030545724055161986611832253908471062033472454173693235945152955065090876044552134849406839943879740327101841508900992821086310902418071512661816787662663014019721504269440941984948163251042058696359461222279759084317339963986665753105668623182744839356158066797807828271053348547287611026944287341956711667271100918134447808482794054633681201209642076709187276895941480277758743502007152341278256602622054767637612668964444358586182522158376682442880414676369779602946634680893344445706277532387099219976715715846508681973713982484540057777026486704381467394939472829125230929291062524852808615964597982825198011710136316822208063211959911901838711377491025651586119241489218927245937322138505368904171040433982148846001090506855028581580859696930525988517085164728194526148394997711302911331810624538333448369426762429341756145239733315011474304413440085381709438117693337132847167984574942291370769828702074076632525403931426935103622949993043889239348684727212172820535102439337758736158217579671035657098119228238656606836365806734216123787868526942765321248126165542311525169853002739336279034648145166426533153192884823673461185039202501429822055950628013292597472163784552062734877024610608296868991907984793840016211546197218347357511216534190748656629914889232010666668250774199925833602482350504499387936347340125483191829264571604102010542637130564310207712654157621992973597999102237467356161808297094568581736682042674341425466751939208258647917188095164916656722540153627869491895713682601956073417871087331727068472670706360077581055312242493331300257362339949563435570661042963221297549605015123333776677476392181777504109718927909969533429773288408615173003378578076600706899946734980521093412305938778066715892629122398490014797558073363730950977556874552661438371008799873409388147990396071083482530706564412587646398479502327840561474512312478553977677955477973497422797431216335836894449325172595058114552652044320472495234600995206019786152838375652699632980008891862124011814227804913084980620509238462215908426185121115455816278475003194776744293913574174764734989417120104505410237207155329229850608280697982734818580334210697406509172960889810606473882995323189934893118553883610037189222893464172019561441570741304419988711651733494543040834776477441417606539549013978041111985074026847075421257633415084004850536650324151572599037009869241829709110423339149342043850419758807339415000481501216247719091756454325654259854568206613264194716220466605576529251552322447459749566478448780062989875519220164170180985726266192598090227361933860795075473075500863229506047264230490166024435013481983784229518881791258893159444262761844940827507467674340878834183756915318808012370314439008802055010850287590521670175983386875843939377344938545)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [5392372780990712193065052062662921990610568771595040019346822313547787,4462220040267770948028628872838272320435434935045434900034875495127060,48260151659181150743525671519338291120941669202183361553314251482262411287,1860294924365849710507858431856785003378434141002821682834042360725998031969982492,1860294924365849710507858431856785003378434141002821682834042360725998031969982497,8378023529665478672447342886312019956025621882017649808818728309403489223494076018898610383394850,949370176427037835850576723993391501010960677563079299306129515176850446679463946613308889124,1860294924365849710507858431856785003378434141002821682834042360725998031969982505,44174317821881137594389452986237470193785010182196029736243469234773432363,1860294924365849710507858431856785003378434141002821682834042360725998031969982512,68632768742795393401479979570162412530821377971993889724751341952760661565965912859370678982883252281,15239536017686525642109384428014393089322016137756585945514033466037119567074296961082,15239536017686525642109384428014393089322016137756585783215142555566624006699514697787,1860294924033999712171555716310350718911378923065989495297169892100094858268612668,5070913132336810586925625677885,733411858164988656082910557754880368899136945221179455,5713813909653025332291532202258558449726628076592937834560,5713813909653025332291532202258558449726592047795918870593,751367136128976827720623064530040859959936544545347653,751370790284510815732596488638656310046795448500787270,751370790284510791140823465366842649543750732941269063,5713813909653025332291532202258558449726628083195377522760,5713813909653025332291531553191735735784289038600570673225,5713813909653025332291532202228843052637742604912611825738,15239536017686525642109384428014393089322016137756585783205239035252340964500321704011,1860294924033999712171555691778440674545115466414880700645141181396668297987070028,15239536017686525642109384428014393097361256397648675981384457272248928096823403452493,15239536017686525642109384428014393097361256397648675981364652649324427289093690464334,57094386983067849622106971450737234614951886311647191740146663039625697359,57536098749262445704502795825922964243908757285866096479677064589948852304,58750806106297584931091312857683720723540152464968084513385668853337528401,58419522281651637869294444576294423501822499234303905958737867690595162194,57977810515457041786898620200439513606614812239324002375159634034279159891,58861234047846233951690268950810972864528554187761811854220437134925469780,57536098749262445704502795825253783977657941265105097635629232483956004950,481286603622789815755500034934164838773928623925392311201620476613396325832791,1860294924033999712171555716310350718911378923065989465586609392207013210342135896,61842909810821564558758560821735490227920941810840145565925405975584872537,1022707950034026643948831339220071353257517361811677929927795475664894845735543771302889363546,124842279056888018060160075587985366928889881759813908923895795859221197356111115248048219,3972342631722647116697490458309973004211288022666664612823786389847911449942399068,15239536017686525642109384428014393089322016137756585702085512603883635658264385001565,751367136128802603148759544036747612160931479221082206,227086782718994105489691856906548915148110811422735998970001526246729236715615,245260739499398512666779906751748642912,46807563547877583522132231801307788727630659461371177438713953,1860294924033999712171555716310350718911378923065989435874839080582227033935943778,1860294924033999712171555716310350718911378923065989475490129558916102819858716771,227086782718994105489691856906548915148110811422735996552445269109830863394916,1860294924033999712171555716310350718911378923065989425968901357616000526046042213,15239536017686525642109384428014393094438253122986870144977096070477690980633172613222,1860294924033999712171555691778448712893323767175053372900194805561737675972647015,227086782718994105489691856906548558336187634932765734399689989680843175598185,1860294924033999712171555691778440674545115466414880690739203310856489200420755562,15239536017686525642109384227098097699641415303135187161198062173327264572829492942955,1860294924033999712171555691778448712893323767175053313468192587486952818242328684,15239536017686525642109384227049051856022108300698037230838013557114897529705745979501,58419522281651637869294444575625243235571683213542908147851827697848260718,15239536017686525642109384227098097707679763620328963853629021707254151614414278727792,751367867281236129334987057997177216977711421076183153,1860294924033999712171555691778448712893432660191573131592585849997487200431872114,4745496967739106792146437002246917770111317663362861206337857961498739,227086782718994105489691856906547933904433040333847740567569452204615796889716,4745496967739106792146437002241457965550604803015040512792697100048501,1860294924033999712171555691778445789890049105369216896192587070447181992447547510,1860294924033999712171555691784435755332002381767083414770628387010702709289490551,481286603622789815755500034932703158670743777484599190153638266206580862195833,1897351107461450104470833746905142625171139615666083323503341942930642829279926394,1860294924033999712171555691778448712893323767175053303571926271077643343750076539,1860294924033999712171555691778448712893323767175053343179962456155694044996016252,115889914114628642071603595773768686817258795957231719903547917277111383147996353744967805,7777240485290293951287924743850205943452041508835489894451920261113745276658955910036293565913214,1352707778200213389924319540722642150326491165727612474921807366243936440457321523114644969599,9078894272840294888014694705529635592669822231650349999485123042139892385700108726093895373527168,949370176427037835850576980117823763486947377934697146055508810470492242470744954469479454849,46807563547877583522224798574563641294224006257431730622568578,1352716730565155649300308097181061392846362744831325588139654133323743857510135917491945314435,1860294924033999712171555716310350718911378923065989425968900914659955576393537668,227086782718994105489691856906548915202570611962637581110418566293593933322373,6459101376909067794939431314547672641363885925625666282483809374318629419423589605853686596787998677862029446,949370176427037835850576656590234828478596083949291123204096839771277165335672310790292084871,264590108488038064505822488963550515237058049928547707187525306479082428478468376852797576,1860294924033999712171555691778440674545115466414880740249551031971920061361395850,481286603622789815755500034932703158670743777484519957154239915616971094333579,15239536017686525642109384428014393097361256397648675981354749129157718199484173883532,5713813909653025332302829991155907520703971398612953602189,1860294924033999712171555716310350718911378923065989465576937542694051227291981967,697487049518191568883243766171242893403086967005255824,46807563547877583522132237782996019133060986608852324296267921,15239536017686525642109384428014393089322908189347915808712196173552690894951382358162,15239536017686525642109384227049027910780174322775955244853980774290127474758411982995,1860294924033999712171555691784435754975190458590593444506056894738420709218949268,1860294924033999712171555691778445789890157998385736724222920417431463281998010517,15239536017686525642109384428014393089322908189347915808712197382478474480783538100374,200602162134785855818984475857304608685577465370775,21371818463347347069784635864025249784947121452205212959831465652616919611522448201880,547999825151509491084501895182199648271277628493267749154433636505,32359305630425763079587142280465367722948321110228488323931148007176419395880959973530,102285088923,717486794555686504531328737723725166791408747901210889102881626307,659896545701769848726997014606375055413168818104525875215972341994,362781852122719931347828798958243633861313744815401411941808541578593563842801,7441328727694920953208408712750273751073737401616105060861754041866674,80553483282402867804632322097452879985356600543448831685466549,5405837934738584505913642591497083800237953889937399482315099014240706,1547524896432635041501742809000139070664289054233827780,109644420801009212987688254911472224349743546098758562641035025028591254391200326232600249555256187377,146525932509378509324898393060420831601287521933811,109644320603275151455438902962478977215686774142317230570799533406810313940614724402642396035053361663]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1591776999621739609192427444160895931838203466391781503900003767745973003475389927291083957748125279975234837788796938588565926708201518202432491127145675713513014442134140932587830167674329585498223685866785300015094396871801834735264869004689672849861007806552808253788933717473500646140264260897442444136234887655142963688799498959972478412685760291432214880718579098356497039339221863002986814045160156316694442241734605763532053288432826959149134180009745456324167974844596271913786284830205760030210133888846211120912739981942916539274926111513242197377723568283611753850431097665227402456318593747805596580450066678831554675052712954086086867498891821145524522274491962674987888461336405682331249032664433594179463668873778996176930021832516771743650093904131143500532123583058001192599155712026534817014301814569630005896974205629831034257051335140061391046285898431425983113943227360544997222655717669868128177938128163184915497935381520797017951983690568791962246666122193153224613468377951448938105596578762050739233291283535415326455516947484170088413604865052006384416205443938301368152373276716760582628556521805535076083488948750456797602967783579128436504766561897746230708487688516831694560580339399575381013348599756260959160409415306340611136342099011849819825633811458705635173358603206746445996994519873105153697783389570465952401213934625947326062672152340387271838998454081732162592086401869488314498270492769279172222585362739976839981577820874040953544862565896228845408779001166967293768070121447019504950523784777727953701254079339992746841532502761887015190343875057388961566949085799694498551707683388279199278662920955386345234129511998758588235374329923972987670722992582001279357300483924752166962324305234166709218536443709212252264373518824362529138894824695423025290005169458919531152891441862336905579514296047743264898153968639563447140603376365682591378106314064019209211765287517595218802869795938131520774597705557292772551556829880555047406686652422489857708876572784840221463262271347089338816228065388343682563123319049132736047055188382875727581447284351083544027760913235020704139408446491721204776093491121295057464597947912772147501117475953126754471940103034015102336513402004342247245334304155780517328292038219591958358349184644919497088895668803892948954278216121550703289033311854982559118758416946835866821018597219071652874809862535899806441645370617985103941143519305533514367595810437361754709204943984387833049545887767603379084377069684107275090291172663692476865241799459206353389437931361384870857769135720701016664721404993748214779528857630956520655703455510056023093029634783688490174005289132349947161409108315818940107369405427539051258799128018116900656874329667174574096219131540669098065652035469726868350482572220735733866122336197402822298311602000034699055141078411150093921011331925531035685068248075248345255021039050948861049081006712034896476867984050968196424241914923801880049442459968215023719283477782839842540382242073089380313428561975353281094064337882736267886643357589937521492816849905271748022288025974538637201269530242739536567558553698855763847584732182327274154130034385011552762648476215076836160264040664189113568395963091386541)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [40242836246231324289216501672090221,579284297819715184588188110625177974310376562868046937596764789359,1860294924033999712171555691778448712893432660191573131596212627528408473471654513,43244315818292582022937685602605682,697487049518191568883243766161570896406200400992180852,44997404164303305083321460570770432514618328326669479685757557,77465162623701252773719609223817031895139358481015,23594858167529844208449983543747379276386769530,699386244425060446962759212459870948645630982866475705784925067900,233962301555014425119827921705714096775,1860294924033999712171555691778440674545115466414880690739203458430441790097169032,46807563547877583522132226483908998042082143758620137210747539,433459799423978853703105128872491416120261382537961678282250548083683870788617554913089827100254127537068269885299365,175073018752262584564336660731908033813068245647124454978345407656076085308528008204753582,27720554531132031177608773324160954440355499281719682681095195421080394449,1860294924034121046741903384422480020960301790203126288938578461734753514171767506,46807563547877584280482787144814791308266257992353560989539027,38182514092714936659712933345858772716523670441929310315995635917763776983841878267680374163789535173760553949908,4660951427333366291468863933798415265742246111743163582930069863804953172275238996828002373890176027757484757,38182514092714936659712933345858772716523670441929310717828226697126762756267335562708644582091882923278513314518,46807563547879046897249966015167976816468931531845871983663831,38182514092714936659607004490967806121754668039309220329655049111931037005448278422715753155679015050244847147736,697487049518191580183547513941648599930395569741372121,35534320707622039927461657899168727787812135816574189815016355991866364046163120248337733412168645535409870009122800271465178,4660951427333366291468863933813240272661330127986215347527894491297488188487223249285264015551080514797542107,568963797281905064876570304418751863493926527312177203981770159483478046516481801654605796099908081654492,38182514092714936659712933345858772716523118275248456367160820076937283665017734365015848590071215177955591428829,35534320707622039927461657900036533636710569002118125149709780796947982391897027309460576058688088979148531647257728948214495,568963797281905064876509596015869809460460294127760608516514563821893802023483517145366754122679982332640,38182514110634535135368544182742129491734092791023190875675464704784554529050633356728601101282704354690946144993,5713813909653025424863621234209985330629800507322875124452,4660951427333366291468865451575187179990484439365589854685932488396096151101431199953386121705598413445372645,4660951427333366291468863933820650966372518364493324135773724828328996158736204263135227770917078468034403048,38182514110634535135368544182742114666727173707006946618658293828606646894095385011735382054112998461199404341994,38182514092714936659712945779303948203488967543895997263738470599065207531156209544964214896199221375252297784043,4660951427333366291468863933820650966372518364493323915088379171254319201239376679788736238827412909226826476,4660951427333366291455933165401343520722005375891636109911065887079611573560998762738007574800628136703793901,523346077309956891974740714269346472723591549805487511663919259126551495111761802076084021615068309493384157721631470,124842279056888018060160077234293908187733263887138126305294908839193428296742620543163119,17255792982498635785991233551503616511470846380564849151529984952928215823385852303709387981167345,697487049518191568883243677029888067948936586636565235,299836184763583539072080629,6699930194347518214126936011603964863014581956767650713903149379656438,1352716730565155649300308097181061392846362744831325588139654133323745066435955532121120021240,383447560584225152182271721596256066080513487404263515234928663290,949370177337730578947928992374244017328542541899273666698424046559695348130031365100048325399,5013508843535238349259587848534805904815409993963582899212034893744865516402855755382068850814197150599926084958349794078,3683332814986300913950089953065430796763804931488589244652128770345039107988134693,135891429498401377129994315975898963233150699164396433085662586602986267289902487721229881631584656351,1113222590450936677008656643169351112572777097375875271551975567584210442692332793916715714545730835291110,3683341862126817459400629236679850010264383196113954718198178721456917141621152743,1515305568981474408557678935790665339447940782968181767117411279076707689363972548022593019252519000746995710154526708967968977575810859719039999]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 90568256859173718511976938368722574870037995750094380878755744143176444133250426586480831987662606530362554946408752589589850920718345061278121412503444653386033533850311727053577414400359980584022381695050550883650476104028089941713550438105605593830573175529705411160560864379125380359785652840876387976684876083962623333839039229299031050368735471884253268015360239769491680064159085396653409690608882944898848546148654720082280162593021300231361474169910742370309968073072654000664071776850001613689804833195144438934648311486460512159821510061429072067173370651209136197012259499973061124718402601292806833072361075932113262799497186497159390636752328460451278036046085644059853001445979424293664392953584398127824919949496655358916708887244698942546164118909849443293709928614511505034226608862660848972391877438358201065397590238057858215954692933206984739525187985692722266783455254600744566896205421160088439019527196683628550174481774205178209401121508031025903894272428730529494143103862577806295625281806101599788474359906120507067801741717796924881040266608152073182395338027056152569272031034988361264659192278739081952664545238561738654839627783011192927209610542255139472838581753306099508760093552771877268256325039509184104951851580139255768734272783045191124182687132735631243509191381793563462960466892902730398555829699526733042920946246502120315185688872828588710839466540944563937565889193993579925110142196095618496360312578864815854203955105989558942930148799018188523472718024861994160591357496486149379711007020014750467978790575540000763351781857854808851180166267043393190927933282317541645147856899916490732573911502279283054579393540088860650252071866735891201549456018244563615085454257851642573422127197762652237609228776890341023618915602225989112794465617764114648403873180613386973260319946862184856737976638024291169176283318498300310388802180556737734373895756761389345857313707667588385839205260463311273882770172188836642471751995626878108146148166993758478959781325704114525494774385267275228439081948845888856989032763632642054254093576526862652573557625253890211240615636998645115292582353798647722297139595508352221793038006392824711644507897023787143102465791462046319594710387155326129099830105456582421597019542604683794576313950839694735437689814480682687954720513403745456834087414009820831025520392777726311077480046606846263360979708903382201609524611879252754316078854254029802677805598436542854767649863766052650493355321198088191900709475135611517694287040790470777288143903779714558445262354310725057614657413898679560249199798188413573637304572885931344528134128990490019255148901687957400859348763313950120469564212655562906270209863160821151357349094966317808650302624541423156378181562246557156509236272758389098616971390816107255765149582102094633969877478941327395889174263727105942274766269897432001983291280101357692700710433354757432486115141595857488858813943066326857147483780522142854963892484543707457604904743547958564669018356584666998881274287261854769770259310952930476560)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1191648652538848147823487007584850306203331503933799302253351911685278209439751259924660065682431502556180,5709606070470958778609252674142918364102761500,3288119874385482498208415915094,670513572756935440783799372440921282776309748688067771,1860294924033999712171555691784435754975190458590593444514519375475723113441893731,1022707950398618002007732285926760248538283921144732642678067420581480617953901577806355537253,128983095350493317943826121997978807315475684498792,5713813909653025424863622856872092775762960225346290720107,233962301564951795799764016896077208941,37971137020589300609477045115297134,2122716329619591389909780567398160029648434606619371368816643613963987464109133949709783768434,562239641540979862744923992638770483452488727944790327852958658341236945425629206826177978819807239314815,951960969014134773848520798968423124548018621574661733992592217601364587176686135096805261492592771702191,951960969014134773848520798995562889368431473518624312151988160501121767707724609924650913287522452872624,2314173998218307222041406143213616356171188,2314173998218307222041406143213616356171193,1022707950034026643948831339216779942629055215486792178915491675107452467447433767579556093376,85374297415179838631258208374476367792923209524797210191371715,699386244425153238067267243003710404959680125753641743708648283636,2356942552849634302752760077143746379341681646895076640765507005994186821560065262534868393725175035469202746942423066427625798999551]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 881305851313823509863374987032590034685438148249055302280588755200775584912360819008986012746008517110818033255103817597840247890264833965801129998223305038058400920219436913048185795560289417077689787762966399357370024138051997333012587323366023696382422165200651773796970652074281146736600341466820510997676916514440775364691906847571665805307978188332828947268679514042415223773156392272864328653871471243135127244085858586612777304795314772398874842724418982284792336294576068589698638312648001196077718892092514444765989115790589177008074071023866484908105778036668441560080654151146481256628056504800327027315480063631524849744702035390283891054451692729668141225555252553623997219725514734267353397868535560944070170353146164784421098858968711068908106495414831841772980842718736370047105971561933220617828623567495422497712848364490414834533377726968878144211506066144341769157057573064536324368625337277191342619968584022336727123118276751381927793634847415151994289982795612862175278085571718864752654453163876032847753243809325533026343837980769106206579689699274935143784622249988708726914901963706080013516992115062523857545458358242212634272783821372939765715370339802477082699689853906031616193194977076000321676497476126368959962428103873849609670014889370442276990243573902165674962079868065874559515683050873814562758195492203873692297881308517751364252253934022442907655879744958358353898707975630517396476181317166550766247985419769869617501365212973612545802202623769590313246533547420944851906444242356051366105796515243385801285136135841573262714075473440155641560148042906050401367349065316377976538993490768639151275023176540260074147624566873880783003688060546639919467001334516837383007939459856555743801667683415423004523684400965948374660377608157832840361010984719930708147946246933830202994037007436470308762352333834274253489677360135658163448106272809079187962141265474259084945722806178374676675571147657967009910013755831015716838978419757897676715441380555091765492202081408391117895020801306311521161356308115898067623245471354793057413999640839083600077923386802090985268674026199716649069272174563793236831507931712932575480593053766121445451255564542540441306284417986536832634421119039716711182278259416086141697265155332202054760091433658070892324713832146214008992841140301210774424137855107077618283980998462941847399359806539794991371904675925260514628268034982421041984122735059223522999052942160137692498450925162661653362569874622669948185069309390560596396141804670511206708265524951951828366568611304427126252361130213609272068315855477548621399983466600323964248516390893894093205608820197974881336175358100411791953266367982976916788732220838234743980534238468396951080788469358551656333158781615233876409627397724760503200399418009746660734986808948973578914428439106646590107140012321328523586673667634466900506083814104378707150004)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4337685633254643545832721911519620091285661104993347680458502212136989173249271693383643336246477376735471821632993074769,312791155447520761115500580790008267749414240578061576151544051978874531674852298057277882064221433589732686038146714,383447560584213164213619540463372607754467760604713559898468032291,14185323849531036225684297069436656304419318163017358392366650961227212152185710184624875200683812,367550689291269701597603572995133185829,36664408835248551948159162307660655202126579214719224344081459831610908457,568963797281905064874991819243955561222132671299509130328519876373895103623509739779011456735564978560810,19262901058287587892454664188097109407480355867395466784852224655981423573348074902710249319915559096560688295349034659962989880463695669,14146718031570879159131302531102137914808058278664124922238367499302730138486273318711,529502640778161448950134969889862552635250730539670462791431088763614555547018421826207841046849441649711898930814792,10393366955492667652599149144033589441045372748,35534320707622039927461657900036501040653563549011034425906707878192709965681455949260630340155889890837334763081460443357007,4716002118273369611939752694610281367619142125208722988708567216102496737797120791541304961521682272577757138,46807563547879046897298966679574365374929435681641750196559844,38483182627596004423018516764269778471652660695729052430943054840525067108220562512371617795385078073188696563702,4605867143503707035610396176525449145433662868599049714442505822850303253113696245101727396913147208997642239]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1445507643887094201514524398525292054450468573304154437105748722223024000352163878848253238227617189639915297000155596246195881247055833716843477801926359203547878366419763733785993544983268690013024503478475575180679797372187743638111756395936242327501728009355124281588401817703742704423310654674582679421468605443211080094705450329209284510574989924551917472533436806929370216635644110459781317335655081064852370139629955832051747359942852844131109837104104623748585497716942480231873994979548497771029483013178038223914344176109254580600268291284634007240690543709865237747782108704361018385835881180492674679059650131020260329393883141586859153953040462142298061350763468620701366913037390643098795055448933327427588023957253878035266962120301236869171612751942870400730318504500436800324010176328799053105937004104537021894380588155725521598112393090769834107475253739432348986224281738891237529890863569595356002227783301877994427592432698419346060545822028271505595853326059271944230226658779045355269304331034327471334102888461754996164912326472090602061022274506109629840856918930191226053760178595939260400986399155111027379180069380389544459155120952714620728294242358115947114215263011179479227507134919753472989047560693233181041695172785067696946282579959641003664740272463068796224128274532320284450286538239846055702349687000105369290711040793883326470306080263464786059783860428656972325714198943021768642756289542242936239012408037528311107553158347075992028899200071473138389590897673259703615357909039147784780745011265993225669665108067334511965153210067643318638355384124081228983942596979544640072149788261121192927795715997420250318655833813491659259165968006366332619629399265570376451920647140841138725358526017448698983832983172729847940245187667679097320067362001139110461166774482518710171451325605174435063840526317535818859890661963451104324213300462061094919106039436746983449705572273723994904385438854641967725785262023768124680221662812511706983413071840962809999231173663424810196930429922854105199356137449682596076916616941972975172495019513813436820187153959589433764108248479629510752729347760844092994175937395249360515567225649613555257701899934555884736042633732299490442316126194543155261022939032611788515174590630156163493233213349988198461441131677013950608957396305475045039793613192526096375531958802725322588889058960504905884882515776444583443805003392451850224030005495220188390144154509706613726320300412595709689031712125319087328061014511765503875434440301308673888284170246622028248673221056179799992939130065656156966982228000050662584397727306627344336502920420199012706930894855448178448920169681513841081015862890526597118207509201928114668891956091516510154114075042135168513803607348935150336116566464203300255618153641816199082665915135894692294432916108)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [395347162392020214413945078521770904199641695480492105354709965054977017389102,8378023529665478672447342886312019956025621873037086864500876025502257387805790071743089309294701,8478221260740278516580777201453411415928375236289265148541208844568868246955130039112443050959054,1860294924034121046741903384521254513171619510391708852523117093293571406464917715,1236025866070996908503142139156776078287061,826532528787956123834290821409382521412740452358016739590634420671018078136196720899377368257782403735977,8478221256761328352615115333258435265055727626019313570056598523526948520157527727555066160325047,1802583365057166528735990620600,87583837226035950260128406251445466371391238641248550339912122,544704594759249383304275985453890664115653678594413439945663422908,5159880378671994836695163249085,122050195081689038321547648039366624291273690194369,691525556414523753890062488331966782480837,1022715908177521638168011087256474169193292425049750963490106616467117598976822939620307640789,5713813909653025332291531472062097320882405350446287004120,1408686131118241389768620800767808996586768429475918864888065020425432853215169935603418507697781002895157515243462735075439334760926,38182514110634535135368531749236245601886741588187110655921554867675448375232845671988554090065853272174895407584,17200751131121402225923731735716321,529502640778161448950134969877429046751360883188467626713018919474210925812853707790434999283153262068201430381076962,529502640778161448950134969881408057616284357622961561410838622235624581157398313828158766151506125134450801193886179,5877663341340160112566573378873059930548736022682903644123258561143268,227088439259506208226489716210116785052331859105273119146897431216293381513701,38182514126312748330613161223016895104661365635675689179776085342972793993627912396459296887440703124500140630504,15239647192571837132840537195799759700814222398568680981167303214594636534814093713897,35569520300631867630058,568963797548927890291341122226637589047584767473104159513392674797360648493463441709157274738143164211691,1841224635652461086460965847515572326775028674942510866923817834690760633180699018377623061428260089036575749497259190093883704975859,87978716745546976303653736641718355017468680742225799932514597118501891638044598579680334853092209617395712819667705715549752110001366518808426540278271]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1264221586595369081145547233585786655915911813971626424823489318119265956645153560266573550829592892177599734990243820669586758675582403098448112844122640700232018962674968856722800963979285569831606421197018822582212522209575124919317190934402755782817588745266322590278724112265626483285169710791698763676520672547558820754603886599520893144365864597794763722368825199779392625839968476088482013567705214301342040812782517199762302752564568142558291791012147770059319509688604041351589327277733784360369709831774553018177934008158330321155658245754997528592057619893194258540234894463144165920396511882283599683727114844239897982510521564805809779421198373285292504657192900242639323841226653312719572622673418766199025033669016482026020105406744250848247094317323086603004109814486016409624800562859469973840407478440195832410319727411737268994483031906367318986703634629638668785272370649912591977493665299169964311463359837765027841976843129305936045154434156009339158093968194704543449323575419109617540931779991369083406270424529591198962722867344129674747118883039920282285276864692646138170274433949042987211679834674025298025355905368279355845232501071672628373857412894565896708989269334686244150528770910042970141444620058329213762926855225683092694715331495962598080415727423219804901089712754014983577497636112102088096175522298548151799546805347506933176238000243455256395934086158715618297276049919986035905211783430899965342058046758843822377237401296399198331164642892618664053205865785897740898902629748707956152558341594630489547652435772626120479660707353769130771686787464501963057420200245663722142152968258422937536352022196429259980909074415654039640855308325266479279034212863999720425678901540624087833056191025824422741790138259972305001554103690409392686609880642194164485045103086007589936401157667889858064832710660914631688771692416087606720152309984715066055572003332267057890099173328893410247647133992485850451642953591881385319549252841302101902994610927440522769630026441613414021598291927153540546991086499017242861661300564414378082119679976351098712877142532782484187974229510434016344119808624272286190273162688626145048028358598389467684800612008031076310269122553816725430731442940082790053432877443892911795486954652183627253981201658597729977838243389631314842281200021373317859125506353600290615442960537876553774294210055324612328826268218945926929619540514325020161098284182491305148692600166448134981164924299678187526994707006407603245530562172563657748463442693176904754524332775554787999396729194140819528222227988965469881120164059720794907426820979395462252232868795330365382512891465147161017278322240656774201868568204854124883113805452184084073011215345587651832325232204201516203397361511265037091389738326804466190186287873130730597540752032697202237848154974032365055134646516753636595674480245222225109411047889831897547452690218628258358179449407383167528069888363276472785100699371587486526504241)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [15239536017686525642109384428014393089322908189347915808751819926216307903396036322110,8478221256761328352615115333258435265056070916993819692994292950644718185069584422493550169662432,38182514126312748330613161223016895104661365824401898671602457583664507147289061322117079511478055044669610501119]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 32047776402473878277983758418343232108804401344797930371480961641902976787680092934256683158151211857798601384030677266854941329911509606992144050042775258089119394054359922618330831386183915269965856466736102405732229817360440157450726160860831190846865600649112993934177085650698062883382793837738763614788246098921011150706883763539522512734213835257409285252129957217291989209769747072202554157817653670954053261833767235169539945443574265370720248397498824799895716186083413089279996128288534842789438474224919416641865340820828150135221217439751551250665546452724427876012361200516819437579174498003234686108488809256659519330868957170372886865248198541014604092552446710818662385752193722591983526611786579721303381065934765676607002167237377751211840602754170169529340723779219944182600737502669960590495000048034483505142271627640778010296946113248902555104729678667367206908172163282541485540724739851146155194008547723812614131238061313758306140753585408822196013927878000665911590146868894210751458006014572336943599729460689485467363957967619263252348777224379865981840879462381130762272979704467743014188769047399228650204258790042022281366986439701043153531446720662752241176490228248067178082659758380134737168523777809667956053053791039411942634952252085016783110051182574314967621446990036480139669596620648459041678993426050689583256246764115191314813816800649009666112169261344649278249587312568730113463826839504802712355240633628881332293399421267766793742991626596137539223274585190294123169467459281512844746895614397923194397924540025982002992484634795910610102935312728346242495255928105310496324318906352569379714091837518980273403840992946382647444211394326926493251661312844369501495884625069349454452661778340335728228523400408746079223569692717554723860445878422301880801545006810601436445857702207015674939679559889400939920495879797104690081450877037445341308567190170319639912824247173356830683027021633342673002004174204733616571653970658653531257431372594160776585079867450342422322179616141667077939784560255005793681501062546653118972201262067684622038385803119429406842961700174460718321071073615464198341784009260111065599048440974568629407360849193278828679095105194279102145479148769408346907496357159101984597996290654537960162614403683637433724622418720730641767584458661538925965084304177143195995746351982172943215666577983006516099955245967385550262147680360475945768984604755684981848406854885036264918615344878982834786744925737245790406751084820973539273799090678997385902051615819470487584166012848756068845050908289497493926429461935536699301608326946099641997064192900590009307719074964622913614393794056303581084405888769267841678640601333441957865371773321325451230811135175368936569093465367448406604493657372445682066307483687940159725844)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [126335341584106212148295571405566264168258423000851001570856295382030886155708628180509798]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 103 s10 9216 (Replay.Compact.unpack 103 9216 59063988881841998028875908575197588072146643056133408082021613645374253855550231732304498593578881344088989104220224215283671935810737136181203282150026003870120797716138580582274174388095910751509766732306858868018053308805014497122694896837325753773410967137148615043200648485584870329543973932242799516813400670416346673482529122152862421035782246281421088148283815719763051756323673082872599336417367674183187667928347209442282931218815193471746219374498668867470354778159450842085529559909626460154483519467286437543176262889966800043318503289013377852745135358549603649425139797328780)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566539144127393548368815258339139215183469923815451144908949266787404611592 := by
  have h := step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))) 9318
  rw [show get s11 9318 = 32566539144127393548368815258339139215183469923815451144908949266787404611592 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566539144127393548368815258339139215183469923815451144908949266787404611592)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b116 : f 116 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566539144127393548368815258339139215183469923815451144908949266787404611592 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566539144127393548368815258339139215183469923815451144908949266787404611592 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=73 ∨ z.val=77 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=182 ∨ z.val=224 ∨ z.val=227 ∨ z.val=233 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b38,b49,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b116,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
    exact eq.mpr (j6.mpr trivial)
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j10.mpr trivial)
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
    exact eq.mpr (j7.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b116 : total t p u 116 = true := by
    have eq : total t p u 116 = true ↔ (∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 51 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 51 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b36 b38 b49 b61 b63 b65 b76 b77 b84 b86 b91 b112 b113 b116 b125 b127

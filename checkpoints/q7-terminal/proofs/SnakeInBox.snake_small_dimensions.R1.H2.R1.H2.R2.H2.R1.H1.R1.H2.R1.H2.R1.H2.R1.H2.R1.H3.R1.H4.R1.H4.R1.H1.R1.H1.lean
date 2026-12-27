import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 11545476112387) (leaf 37933755179011))) (.fork (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)) (.fork (leaf 4342021) (leaf 8246941245443))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 39035280089091))) (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (.fork (leaf 40134925950983) (leaf 22541129293829)) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 653673446876986924340606976004) (leaf 18143619719177))) (.fork (.fork (leaf 57729259741193) (leaf 4227337)) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 42334217707533))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 17043571204103) (leaf 43431850270727))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 668530540958600925356459376646)) (.fork (leaf 4210959) (leaf 4260111))) (.fork (.fork (leaf 4342031) (leaf 79716807745545)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4292881) (leaf 4342033))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374801) (leaf 46732801155093)) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 64327134912533) (leaf 30238247673863)) (.fork (leaf 47832447000599) (leaf 84114854322199)))) (.fork (.fork (.fork (leaf 84114854322197) (leaf 48929945329673)) (.fork (leaf 48930482233353) (leaf 84114854322185))) (.fork (.fork (leaf 84118612484121) (leaf 84118612418569)) (.fork (leaf 66526426636313) (leaf 85214231765019))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 76] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 44, 76] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 28, 44, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 85216110813211) (leaf 85218258296859)) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4374811)))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 18143888236557)) (.fork (leaf 33537319477275) (leaf 51129505521691))) (.fork (.fork (leaf 18144022454295) (leaf 18144022454287)) (.fork (leaf 34636831121435) (leaf 34636696870927))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 30] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 35736342749201) (leaf 53330676293663))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (leaf 713101823203226734181090525200)))) (.fork (.fork (.fork (leaf 713101823203226734181224742928) (leaf 713101823203226734181224775704)) (.fork (leaf 713101823203087120943374598160) (leaf 4227361))) (.fork (.fork (leaf 4292897) (leaf 4342049)) (.fork (leaf 4374817) (leaf 54428308889603))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 30239321546759)))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4358439) (.fork (leaf 22542605918217) (leaf 57727112241161)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 66527500378153) (leaf 4227369)))) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (leaf 4358441))) (.fork (.fork (leaf 4374825) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (leaf 4243755))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4374827)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95111849811981)))) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 4292909) (leaf 4374829))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (leaf 63225610018867))) (.fork (.fork (leaf 99513654485029) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))) (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 66528305684533) (leaf 4243765))) (.fork (.fork (leaf 65425170161703) (leaf 100613300346919)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)) (.fork (leaf 4210999) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813353) (leaf 66524279136309)) (.fork (leaf 35737953558569) (leaf 66524816023607)))) (.fork (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (leaf 35737953542185))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (.fork (leaf 34638576050203) (leaf 67623924883483)) (.fork (leaf 35738222026797) (leaf 33539064504365)))) (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570745373) (leaf 35738356244535))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 69823350956063))) (.fork (.fork (leaf 70927023349823) (leaf 35738356260897)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 42336097181701) (leaf 46734143692805)))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541))) (.fork (.fork (leaf 48933972287557) (leaf 51132995575877)) (.fork (leaf 4342085) (leaf 4391237))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 43435608825863)) (.fork (leaf 807196751205625974773244248070) (leaf 4260167))) (.fork (.fork (leaf 4391239) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))) (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689))) (.fork (.fork (leaf 66527500640329) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 50033081294923) (leaf 58829174317131))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4211019) (leaf 4243787)))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (leaf 51132727140365))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (leaf 4342093))) (.fork (.fork (leaf 4391245) (leaf 62129856716879)) (.fork (leaf 44535523156041) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 62127843434569)) (.fork (leaf 62127843418185) (leaf 44535388905489))) (.fork (.fork (leaf 62128917192781) (leaf 62127843418129)) (.fork (leaf 62127843385361) (leaf 836910939368709853920291733522))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 48934106603603)) (.fork (leaf 4391251) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 66528305946709)) (.fork (leaf 4391253) (leaf 65426781003847)))) (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815667870933741150711365654) (leaf 66528440164439))) (.fork (.fork (leaf 4391255) (leaf 48934106603593)) (.fork (leaf 66526426882133) (leaf 66526963769431))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (leaf 66526963769429))) (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526426767385) (leaf 851768032564776548909739212824)))) (.fork (.fork (.fork (leaf 4342105) (leaf 51133398278171)) (.fork (leaf 51133398212635) (leaf 67626072694811))) (.fork (.fork (leaf 67626072629275) (leaf 68725987057741)) (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 861672762837928402911926845468)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4342109) (leaf 4391261))) (.fork (.fork (leaf 69825364418639) (leaf 69825364353055)) (.fork (leaf 53332555800657) (leaf 53332555800609)))) (.fork (.fork (.fork (leaf 4366867) (leaf 124801482793059)) (.fork (leaf 124801751228515) (leaf 124801751244899))) (.fork (.fork (leaf 124802288115811) (leaf 124802288148579)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 57731139264581))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4243813)) (.fork (leaf 4358501) (leaf 61029808365607)))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 66528037642343) (leaf 62129454243881))) (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 62129454227497) (leaf 66527500738601))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (leaf 66527500509225))) (.fork (.fork (leaf 70926621089897) (leaf 61030076801099)) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (.fork (leaf 58830516477995) (leaf 69826572574827)) (.fork (leaf 62129856929871) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574799) (leaf 70927023743087)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (leaf 67627817787491))) (.fork (.fork (leaf 64329148555315) (leaf 65428660183123)) (.fork (leaf 67627683438675) (.fork (leaf 68727597867123) (leaf 66528306159669)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64329148440629) (leaf 68727597867109)) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 68727329300565)))) (.fork (.fork (.fork (leaf 921101138278638931019851006004) (leaf 4243829)) (.fork (leaf 69827109511283) (leaf 66528440377399))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (leaf 66528440279127))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975260727) (leaf 69826975031351))) (.fork (.fork (leaf 70927023808631) (leaf 70926621139001)) (.fork (leaf 66528440164409) (leaf 66528305946681)))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (leaf 4276601))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 44, 28] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (leaf 69827377979507))) (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739)))) (.fork (.fork (.fork (leaf 137997098901619) (leaf 137997098901611)) (.fork (leaf 137997098901563) (leaf 137997233119347))) (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (leaf 70927023841403))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 69827243729007))) (.fork (.fork (leaf 69827243663423) (leaf 69826975227967)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071)))) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808577)) (.fork (leaf 70927023743041) (.fork (leaf 70926889590897) (leaf 70926889590881)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525313)) (.fork (leaf 70926621089889) (leaf 70926621089857))) (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (leaf 4571523))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (leaf 4473221))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 83022725570691)) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (leaf 84122371432583)))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110511187370119)) (.fork (leaf 84122371432581) (leaf 110510650499205))) (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 85221614641283) (leaf 85221748859011))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113811198713999) (leaf 113811198697607)))) (.fork (.fork (.fork (leaf 131405532487823) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (leaf 4424081))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4538769))) (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117110136283269) (.fork (leaf 101716973527189) (leaf 134704470073493)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878))) (.fork (.fork (leaf 101717107744919) (leaf 119311441272983)) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (.fork (leaf 101715094446105) (leaf 101715094347801)) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 92, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [68, 92, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (leaf 4522393))) (.fork (.fork (leaf 87421711769627) (leaf 120407060602907)) (.fork (leaf 102815008776219) (leaf 1015176725534081272640691126410)))) (.fork (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (leaf 121506572230805))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4489629)) (.fork (leaf 4522397) (leaf 87421577519247))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 99517413531813)) (.fork (leaf 99517413499013) (leaf 125905692565637))) (.fork (.fork (leaf 96218610196615) (leaf 100617059360903)) (.fork (leaf 1044890913106860332580175134758) (leaf 105015642808487)))) (.fork (.fork (.fork (leaf 4407719) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 97318390292525))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 97318390243373))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 66, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 103915460010029) (leaf 95118829920301))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4555183)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 97318390276241))) (.fork (.fork (leaf 106114751766673) (leaf 102816619602099)) (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)))) (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4440501)) (.fork (leaf 4473269) (leaf 1084509830362486425114991837238))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 106115691389111) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 106115288719513) (leaf 106115288703129)))) (.fork (.fork (.fork (leaf 101716973658265) (leaf 105015911211163)) (.fork (leaf 106115557187757) (leaf 103916399665325))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 103915996946589))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (.fork (leaf 106115691372719) (leaf 106115691307167)) (.fork (leaf 1104319288916514746063144599614) (leaf 1104319288916514748262704726078)))) (.fork (.fork (.fork (leaf 1104319288916514748262704857150) (leaf 4407743)) (.fork (leaf 141300197744829) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87, 79, 127, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 87, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4596271))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 125908377215173)))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377182341) (leaf 1119166712108040132263515553860))) (.fork (.fork (leaf 1119166712108040133912984830020) (leaf 4473285)) (.fork (leaf 118211393167559) (.fork (leaf 113812943986823) (leaf 114912858284231)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [106, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 114, 34] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 110514274869385)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 4424137)))) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4587977) (leaf 1134023806189555049689116655690))) (.fork (.fork (leaf 4407755) (leaf 4587979)) (.fork (leaf 122609439662223) (leaf 1143928535577249675704961974350))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558))) (.fork (.fork (leaf 123710025113807) (leaf 4407759)) (.fork (leaf 4587983) (leaf 123709085573321)))) (.fork (.fork (.fork (leaf 114912858284177) (leaf 123709085573265)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 1148880899717676649354309533776) (leaf 4587985)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (leaf 4473301))) (.fork (.fork (leaf 122609976631495) (leaf 122609976631447)) (.fork (leaf 122609976631383) (leaf 1163737993836125587323841855574)))) (.fork (.fork (.fork (leaf 123710025179351) (leaf 123709622509781)) (.fork (leaf 119311441764505) (leaf 123709622509769))) (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 123709622493385) (leaf 123709622493337))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 123709622395033)) (.fork (leaf 122610379350171) (leaf 121510733373595))) (.fork (.fork (leaf 122610245001371) (leaf 139103322218715)) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218653)) (.fork (leaf 141304224555229) (leaf 123710025195735))) (.fork (.fork (leaf 123710025195727) (leaf 123710025162959)) (.fork (leaf 123710025162911) (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4563499) (leaf 4588001))) (.fork (.fork (leaf 129208120270947) (leaf 128108474425541)) (.fork (leaf 134705544192197) (leaf 127008828350631))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1208304440598833875863278518376) (leaf 4473321)) (.fork (leaf 130307900334283) (leaf 131407411962059))) (.fork (.fork (leaf 129207851638955) (leaf 4530727)) (.fork (leaf 134706483716307) (leaf 134706483716275)))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 1238016210762704572061983342708)) (.fork (leaf 1238016210762704572061983604852) (leaf 4473333))) (.fork (.fork (leaf 4497955) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4432411)) (.fork (leaf 141304224555201) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1450033))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1679437)))) (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 84122370514961) (leaf 137998441078801)))) (.fork (.fork (.fork (leaf 100617461096501) (leaf 138000991215671)) (.fork (leaf 138003004481621) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 11677319179) (leaf 12080734260))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 25 26 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13825064971)) (.fork (leaf 13825564750) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 9866182672)) (.fork (leaf 9663963152) (leaf 95667175669776)))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (leaf 9664225296))) (.fork (.fork (leaf 109960827043856) (leaf 113259361976336)) (.fork (leaf 116557896908816) (leaf 117657408552976))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩,⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 59 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩,⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩,⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 1204259) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (leaf 1204291)))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 11677319203) (leaf 11678277678))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩,⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩,⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 13422362659)) (.fork (leaf 13825761358) (leaf 16643981347))) (.fork (.fork (leaf 16644333688) (leaf 98967723868206)) (.fork (leaf 100067235512366) (leaf 105564793733166)))) (.fork (.fork (.fork (leaf 11677491246) (leaf 109962840309806)) (.fork (leaf 113261375242286) (leaf 116559910174766))) (.fork (.fork (leaf 117659421818926) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 105565196386356)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩,⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 59 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩,⟨(jointC h 22 0 61 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (leaf 136351522422836))) (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 136351656640566) (leaf 109964048269376)))) (.fork (.fork (.fork (leaf 113262583201856) (leaf 136352327729216)) (.fork (leaf 13422362691) (leaf 13825065027))) (.fork (.fork (leaf 13826023502) (leaf 16643981379)) (.fork (leaf 16644595832) (leaf 113263120072776))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 59 0 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩,⟨(jointC h 32 1 59 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 136352864600136) (leaf 138551887888456))) (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 136353267253326) (leaf 138552290541646)))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 136353804124246)) (.fork (leaf 138555109113976) (leaf 2236427))) (.fork (.fork (leaf 2433163) (leaf 2465803)) (.fork (leaf 2629643) (leaf 2629771))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩,⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩,⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 41 0 59 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩,⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 3022859) (leaf 3022987))) (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3350667)))) (.fork (.fork (.fork (leaf 3530891) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3940491))) (.fork (.fork (leaf 19932512272) (leaf 21543125008)) (.fork (leaf 22348431376) (leaf 23019520016))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 37 0 (by decide)),(endpointC h 7 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764350480) (leaf 25301221392)) (.fork (leaf 27448705040) (leaf 30133059600))) (.fork (.fork (leaf 31475236880) (leaf 32280543248)) (.fork (leaf 2433171) (leaf 2531475)))) (.fork (.fork (.fork (leaf 2629779) (leaf 2728083)) (.fork (leaf 3022995) (leaf 3088531))) (.fork (.fork (leaf 3285139) (leaf 3350675)) (.fork (leaf 3530899) (.fork (leaf 3580051) (leaf 3596435)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩,⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 41 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩,⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 37 0 (by decide))⟩,⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩,⟨(endpointC h 8 1 22 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3858579) (leaf 2236451))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2629667) (leaf 2629795)))) (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 3022883) (leaf 3023011))) (.fork (.fork (leaf 3088419) (leaf 3285027)) (.fork (leaf 3285155) (leaf 3350691))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3530915) (leaf 3678243)) (.fork (leaf 3678371) (leaf 3940515))) (.fork (.fork (leaf 18322145326) (leaf 19932758062)) (.fork (leaf 20201193518) (leaf 21543370798)))) (.fork (.fork (.fork (leaf 22080241710) (leaf 24764596270)) (.fork (leaf 25301467182) (leaf 26912079918))) (.fork (.fork (leaf 27448950830) (leaf 30133305390)) (.fork (leaf 32280789038) (leaf 19932807220))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩,⟨(endpointC h 22 0 21 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 24764645428) (leaf 26912129076))) (.fork (.fork (leaf 28925394996) (leaf 30133354548)) (.fork (leaf 32280838196) (leaf 19932823606)))) (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 24764661814) (leaf 26912145462))) (.fork (.fork (leaf 30133370934) (leaf 19932905536)) (.fork (leaf 21543518272) (leaf 22080389184))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩,⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩,⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 31 1 (by decide)),(endpointC h 31 0 19 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764743744) (leaf 26912227392)) (.fork (leaf 30133452864) (leaf 2236483))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2629699) (leaf 2629827)))) (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2728003) (leaf 3022915))) (.fork (.fork (leaf 3023043) (leaf 3088451)) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3350723)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩,⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩,⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3530947) (leaf 3678275)) (.fork (leaf 3678403) (leaf 3743939))) (.fork (.fork (leaf 3940547) (leaf 18322358344)) (.fork (leaf 19932971080) (leaf 21543583816)))) (.fork (.fork (.fork (leaf 22080454728) (leaf 24764809288)) (.fork (leaf 25301680200) (leaf 26912292936))) (.fork (.fork (leaf 27449163848) (leaf 28925558856)) (.fork (leaf 29328212040) (leaf 30133518408))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩,⟨(endpointC h 35 0 19 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 35 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩,⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 11 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩,⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32281002056) (leaf 18322407502)) (.fork (leaf 19933020238) (leaf 21543632974))) (.fork (.fork (leaf 22080503886) (leaf 24764858446)) (.fork (leaf 25301729358) (leaf 26912342094)))) (.fork (.fork (.fork (leaf 27449213006) (leaf 28925608014)) (.fork (leaf 29328261198) (leaf 30133567566))) (.fork (.fork (leaf 31475744846) (leaf 32281051214)) (.fork (leaf 19933069396) (leaf 21543682132))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 38 0 7 0 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩,⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 11 1 (by decide)),(endpointC h 38 0 22 1 (by decide))⟩,⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 41 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩,⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080553044) (leaf 24764907604)) (.fork (leaf 26912391252) (leaf 30133616724))) (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 24764923990) (leaf 26912407638)))) (.fork (.fork (.fork (leaf 30133633110) (leaf 17517445240)) (.fork (leaf 18322751608) (leaf 19933364344))) (.fork (.fork (leaf 20201799800) (leaf 20738670712)) (.fork (leaf 20872888440) (leaf 21543977080))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 35 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩,⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 59 0 1 0 (by decide))⟩,⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 21 0 (by decide)),(endpointC h 59 0 25 0 (by decide))⟩,⟨(endpointC h 59 0 26 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080847992) (leaf 22349283448)) (.fork (leaf 23020372088) (leaf 24765202552))) (.fork (.fork (leaf 25704726648) (leaf 26912686200)) (.fork (leaf 27449557112) (leaf 28925952120)))) (.fork (.fork (.fork (leaf 30133911672) (leaf 30670782584)) (.fork (leaf 31476088952) (leaf 32281395320))) (.fork (.fork (leaf 22349316220) (leaf 24765235324)) (.fork (leaf 26912718972) (.fork (leaf 30670815356) (leaf 32281428092)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 37 0 (by decide))⟩,⟨(endpointC h 59 0 42 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 62 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩,⟨(endpointC h 59 0 11 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 35 1 (by decide))⟩,⟨(endpointC h 59 0 41 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 37 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 11545476112387) (leaf 37933755179011))) (.fork (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)) (.fork (leaf 4342021) (leaf 8246941245443))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 21441483431939)) (.fork (leaf 39033669476355) (leaf 39035280089091))) (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (.fork (leaf 40134925950983) (leaf 22541129293829)) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697)))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 653673446876986924340606976004) (leaf 18143619719177))) (.fork (.fork (leaf 57729259741193) (leaf 4227337)) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 42334217707533))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 17043571204103) (leaf 43431850270727))))) (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 668530540958600925356459376646)) (.fork (leaf 4210959) (leaf 4260111))) (.fork (.fork (leaf 4342031) (leaf 79716807745545)) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))) (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4292881) (leaf 4342033))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374801) (leaf 46732801155093)) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 64327134912533) (leaf 30238247673863)) (.fork (leaf 47832447000599) (leaf 84114854322199)))) (.fork (.fork (.fork (leaf 84114854322197) (leaf 48929945329673)) (.fork (leaf 48930482233353) (leaf 84114854322185))) (.fork (.fork (leaf 84118612484121) (leaf 84118612418569)) (.fork (leaf 66526426636313) (leaf 85214231765019))))) (.fork (.fork (.fork (.fork (leaf 85216110813211) (leaf 85218258296859)) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4374811)))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 18143888236557)) (.fork (leaf 33537319477275) (leaf 51129505521691))) (.fork (.fork (leaf 18144022454295) (leaf 18144022454287)) (.fork (leaf 34636831121435) (leaf 34636696870927)))))) (.fork (.fork (.fork (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 35736342749201) (leaf 53330676293663))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (leaf 713101823203226734181090525200)))) (.fork (.fork (.fork (leaf 713101823203226734181224742928) (leaf 713101823203226734181224775704)) (.fork (leaf 713101823203087120943374598160) (leaf 4227361))) (.fork (.fork (leaf 4292897) (leaf 4342049)) (.fork (leaf 4374817) (leaf 54428308889603))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 30239321546759)))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4358439) (.fork (leaf 22542605918217) (leaf 57727112241161))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 66527500378153) (leaf 4227369)))) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (leaf 4358441))) (.fork (.fork (leaf 4374825) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (leaf 4243755))))) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4374827)) (.fork (leaf 95111044505637) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95111849811981)))) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 4292909) (leaf 4374829))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713)))))) (.fork (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (leaf 63225610018867))) (.fork (.fork (leaf 99513654485029) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))) (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 66528305684533) (leaf 4243765))) (.fork (.fork (leaf 65425170161703) (leaf 100613300346919)) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886))))) (.fork (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)) (.fork (leaf 4210999) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813353) (leaf 66524279136309)) (.fork (leaf 35737953558569) (leaf 66524816023607)))) (.fork (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (leaf 35737953542185))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (.fork (leaf 34638576050203) (leaf 67623924883483)) (.fork (leaf 35738222026797) (leaf 33539064504365)))) (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570745373) (leaf 35738356244535))))) (.fork (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 69823350956063))) (.fork (.fork (leaf 70927023349823) (leaf 35738356260897)) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 42336097181701) (leaf 46734143692805)))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541))) (.fork (.fork (leaf 48933972287557) (leaf 51132995575877)) (.fork (leaf 4342085) (leaf 4391237))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 43435608825863)) (.fork (leaf 807196751205625974773244248070) (leaf 4260167))) (.fork (.fork (leaf 4391239) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))) (.fork (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (leaf 62129454063689))) (.fork (.fork (leaf 66527500640329) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 50033081294923) (leaf 58829174317131))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043)) (.fork (leaf 4211019) (leaf 4243787)))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (leaf 51132727140365))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (leaf 4342093))) (.fork (.fork (leaf 4391245) (leaf 62129856716879)) (.fork (leaf 44535523156041) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 62127843434569)) (.fork (leaf 62127843418185) (leaf 44535388905489))) (.fork (.fork (leaf 62128917192781) (leaf 62127843418129)) (.fork (leaf 62127843385361) (leaf 836910939368709853920291733522)))))) (.fork (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 48934106603603)) (.fork (leaf 4391251) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 66528305946709)) (.fork (leaf 4391253) (leaf 65426781003847)))) (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)) (.fork (leaf 846815667870933741150711365654) (leaf 66528440164439))) (.fork (.fork (leaf 4391255) (leaf 48934106603593)) (.fork (leaf 66526426882133) (leaf 66526963769431))))) (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (leaf 66526963769429))) (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526426767385) (leaf 851768032564776548909739212824)))) (.fork (.fork (.fork (leaf 4342105) (leaf 51133398278171)) (.fork (leaf 51133398212635) (leaf 67626072694811))) (.fork (.fork (leaf 67626072629275) (leaf 68725987057741)) (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 861672762837928402911926845468)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4342109) (leaf 4391261))) (.fork (.fork (leaf 69825364418639) (leaf 69825364353055)) (.fork (leaf 53332555800657) (leaf 53332555800609)))) (.fork (.fork (.fork (leaf 4366867) (leaf 124801482793059)) (.fork (leaf 124801751228515) (leaf 124801751244899))) (.fork (.fork (leaf 124802288115811) (leaf 124802288148579)) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 57731139264581))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4243813)) (.fork (leaf 4358501) (leaf 61029808365607)))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 66528037642343) (leaf 62129454243881))) (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 62129454227497) (leaf 66527500738601)))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (leaf 66527500509225))) (.fork (.fork (leaf 70926621089897) (leaf 61030076801099)) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (.fork (leaf 58830516477995) (leaf 69826572574827)) (.fork (leaf 62129856929871) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574799) (leaf 70927023743087)) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568))))) (.fork (.fork (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (leaf 4227441))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 65428794531939) (leaf 67627817787491))) (.fork (.fork (leaf 64329148555315) (leaf 65428660183123)) (.fork (leaf 67627683438675) (.fork (leaf 68727597867123) (leaf 66528306159669))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64329148440629) (leaf 68727597867109)) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 68727329300565)))) (.fork (.fork (.fork (leaf 921101138278638931019851006004) (leaf 4243829)) (.fork (leaf 69827109511283) (leaf 66528440377399))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (leaf 66528440279127))))) (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975260727) (leaf 69826975031351))) (.fork (.fork (leaf 70927023808631) (leaf 70926621139001)) (.fork (leaf 66528440164409) (leaf 66528305946681)))) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (leaf 4276601)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (leaf 69827377979507))) (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (leaf 137997233135739)))) (.fork (.fork (.fork (leaf 137997098901619) (leaf 137997098901611)) (.fork (leaf 137997098901563) (leaf 137997233119347))) (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (leaf 70927023841403))))) (.fork (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4243837)) (.fork (leaf 4268551) (leaf 69827243729007))) (.fork (.fork (leaf 69827243663423) (leaf 69826975227967)) (.fork (leaf 945862961526514563876414799934) (leaf 4211071)))) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808577)) (.fork (leaf 70927023743041) (.fork (leaf 70926889590897) (leaf 70926889590881)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525313)) (.fork (leaf 70926621089889) (leaf 70926621089857))) (.fork (.fork (leaf 70926084087873) (leaf 74225961426947)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (leaf 4571523))) (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (leaf 4473221))))) (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 83022725570691)) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (leaf 84122371432583)))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110511187370119)) (.fork (leaf 84122371432581) (leaf 110510650499205))) (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 85221614641283) (leaf 85221748859011)))))) (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113811198713999) (leaf 113811198697607)))) (.fork (.fork (.fork (leaf 131405532487823) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 990414902064898750246649168008) (leaf 4424081))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (leaf 4538769))) (.fork (.fork (leaf 4571537) (leaf 85222151577731)) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117110136283269) (.fork (leaf 101716973527189) (leaf 134704470073493))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878))) (.fork (.fork (leaf 101717107744919) (leaf 119311441272983)) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (.fork (leaf 101715094446105) (leaf 101715094347801)) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352))))) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (leaf 4522393))) (.fork (.fork (leaf 87421711769627) (leaf 120407060602907)) (.fork (leaf 102815008776219) (leaf 1015176725534081272640691126410)))) (.fork (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (leaf 121506572230805))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4489629)) (.fork (leaf 4522397) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 99517413531813)) (.fork (leaf 99517413499013) (leaf 125905692565637))) (.fork (.fork (leaf 96218610196615) (leaf 100617059360903)) (.fork (leaf 1044890913106860332580175134758) (leaf 105015642808487)))) (.fork (.fork (.fork (leaf 4407719) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 97318390292525))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 97318390243373))))) (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 103915460010029) (leaf 95118829920301))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)))) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4555183)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 97318390276241))) (.fork (.fork (leaf 106114751766673) (leaf 102816619602099)) (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)))) (.fork (.fork (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)) (.fork (leaf 1079557465668652625655669882932) (leaf 1079540540559590555808458506292))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4440501)) (.fork (leaf 4473269) (leaf 1084509830362486425114991837238))))) (.fork (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)) (.fork (leaf 106115691389111) (leaf 106115288719541))) (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 106115288719513) (leaf 106115288703129)))) (.fork (.fork (.fork (leaf 101716973658265) (leaf 105015911211163)) (.fork (leaf 106115557187757) (leaf 103916399665325))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 103915996946589)))))) (.fork (.fork (.fork (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (.fork (leaf 106115691372719) (leaf 106115691307167)) (.fork (leaf 1104319288916514746063144599614) (leaf 1104319288916514748262704726078)))) (.fork (.fork (.fork (leaf 1104319288916514748262704857150) (leaf 4407743)) (.fork (leaf 141300197744829) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))) (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4596271))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 125908377215173)))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377182341) (leaf 1119166712108040132263515553860))) (.fork (.fork (leaf 1119166712108040133912984830020) (leaf 4473285)) (.fork (leaf 118211393167559) (.fork (leaf 113812943986823) (leaf 114912858284231))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 110514274869385)) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129066605497276867736515969096)) (.fork (leaf 1129071441495734758279361364040) (leaf 4424137)))) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4587977) (leaf 1134023806189555049689116655690))) (.fork (.fork (leaf 4407755) (leaf 4587979)) (.fork (leaf 122609439662223) (leaf 1143928535577249675704961974350))))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558))) (.fork (.fork (leaf 123710025113807) (leaf 4407759)) (.fork (leaf 4587983) (leaf 123709085573321)))) (.fork (.fork (.fork (leaf 114912858284177) (leaf 123709085573265)) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 1148880899717676649354309533776) (leaf 4587985)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (leaf 4473301))) (.fork (.fork (leaf 122609976631495) (leaf 122609976631447)) (.fork (leaf 122609976631383) (leaf 1163737993836125587323841855574)))) (.fork (.fork (.fork (leaf 123710025179351) (leaf 123709622509781)) (.fork (leaf 119311441764505) (leaf 123709622509769))) (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 123709622493385) (leaf 123709622493337))))) (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 123709622395033)) (.fork (leaf 122610379350171) (leaf 121510733373595))) (.fork (.fork (leaf 122610245001371) (leaf 139103322218715)) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218653)) (.fork (leaf 141304224555229) (leaf 123710025195735))) (.fork (.fork (leaf 123710025195727) (leaf 123710025162959)) (.fork (leaf 123710025162911) (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4563499) (leaf 4588001))) (.fork (.fork (leaf 129208120270947) (leaf 128108474425541)) (.fork (leaf 134705544192197) (leaf 127008828350631))))) (.fork (.fork (.fork (.fork (leaf 1208304440598833875863278518376) (leaf 4473321)) (.fork (leaf 130307900334283) (leaf 131407411962059))) (.fork (.fork (leaf 129207851638955) (leaf 4530727)) (.fork (leaf 134706483716307) (leaf 134706483716275)))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 1238016210762704572061983342708)) (.fork (leaf 1238016210762704572061983604852) (leaf 4473333))) (.fork (.fork (leaf 4497955) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4432411)) (.fork (leaf 141304224555201) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1351717))) (.fork (.fork (leaf 1368103) (leaf 1384489)) (.fork (leaf 1400875) (leaf 1450033))))) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1679437)))) (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 84122370514961) (leaf 137998441078801)))) (.fork (.fork (.fork (leaf 100617461096501) (leaf 138000991215671)) (.fork (leaf 138003004481621) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 11677319179) (leaf 12080734260))))) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13825064971)) (.fork (leaf 13825564750) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 9866182672)) (.fork (leaf 9663963152) (leaf 95667175669776)))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (leaf 9664225296))) (.fork (.fork (leaf 109960827043856) (leaf 113259361976336)) (.fork (leaf 116557896908816) (leaf 117657408552976)))))) (.fork (.fork (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 1204259) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (leaf 1204291)))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 13422362659)) (.fork (leaf 13825761358) (leaf 16643981347))) (.fork (.fork (leaf 16644333688) (leaf 98967723868206)) (.fork (leaf 100067235512366) (leaf 105564793733166)))) (.fork (.fork (.fork (leaf 11677491246) (leaf 109962840309806)) (.fork (leaf 113261375242286) (leaf 116559910174766))) (.fork (.fork (leaf 117659421818926) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 105565196386356)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (leaf 136351522422836))) (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 136351656640566) (leaf 109964048269376)))) (.fork (.fork (.fork (leaf 113262583201856) (leaf 136352327729216)) (.fork (leaf 13422362691) (leaf 13825065027))) (.fork (.fork (leaf 13826023502) (leaf 16643981379)) (.fork (leaf 16644595832) (leaf 113263120072776))))) (.fork (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 136352864600136) (leaf 138551887888456))) (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 136353267253326) (leaf 138552290541646)))) (.fork (.fork (.fork (leaf 136353669906516) (leaf 136353804124246)) (.fork (leaf 138555109113976) (leaf 2236427))) (.fork (.fork (leaf 2433163) (leaf 2465803)) (.fork (leaf 2629643) (leaf 2629771)))))) (.fork (.fork (.fork (.fork (.fork (leaf 2695179) (leaf 2695307)) (.fork (leaf 3022859) (leaf 3022987))) (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3285131) (leaf 3350667)))) (.fork (.fork (.fork (leaf 3530891) (leaf 3678219)) (.fork (leaf 3678347) (leaf 3940491))) (.fork (.fork (leaf 19932512272) (leaf 21543125008)) (.fork (leaf 22348431376) (leaf 23019520016))))) (.fork (.fork (.fork (.fork (leaf 24764350480) (leaf 25301221392)) (.fork (leaf 27448705040) (leaf 30133059600))) (.fork (.fork (leaf 31475236880) (leaf 32280543248)) (.fork (leaf 2433171) (leaf 2531475)))) (.fork (.fork (.fork (leaf 2629779) (leaf 2728083)) (.fork (leaf 3022995) (leaf 3088531))) (.fork (.fork (leaf 3285139) (leaf 3350675)) (.fork (leaf 3530899) (.fork (leaf 3580051) (leaf 3596435))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3858579) (leaf 2236451))) (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2629667) (leaf 2629795)))) (.fork (.fork (.fork (leaf 2695203) (leaf 2695331)) (.fork (leaf 3022883) (leaf 3023011))) (.fork (.fork (leaf 3088419) (leaf 3285027)) (.fork (leaf 3285155) (leaf 3350691))))) (.fork (.fork (.fork (.fork (leaf 3530915) (leaf 3678243)) (.fork (leaf 3678371) (leaf 3940515))) (.fork (.fork (leaf 18322145326) (leaf 19932758062)) (.fork (leaf 20201193518) (leaf 21543370798)))) (.fork (.fork (.fork (leaf 22080241710) (leaf 24764596270)) (.fork (leaf 25301467182) (leaf 26912079918))) (.fork (.fork (leaf 27448950830) (leaf 30133305390)) (.fork (leaf 32280789038) (leaf 19932807220)))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543419956) (leaf 22080290868)) (.fork (leaf 24764645428) (leaf 26912129076))) (.fork (.fork (leaf 28925394996) (leaf 30133354548)) (.fork (leaf 32280838196) (leaf 19932823606)))) (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 24764661814) (leaf 26912145462))) (.fork (.fork (leaf 30133370934) (leaf 19932905536)) (.fork (leaf 21543518272) (leaf 22080389184))))) (.fork (.fork (.fork (.fork (leaf 24764743744) (leaf 26912227392)) (.fork (leaf 30133452864) (leaf 2236483))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2629699) (leaf 2629827)))) (.fork (.fork (.fork (leaf 2695235) (leaf 2695363)) (.fork (leaf 2728003) (leaf 3022915))) (.fork (.fork (leaf 3023043) (leaf 3088451)) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3350723)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3530947) (leaf 3678275)) (.fork (leaf 3678403) (leaf 3743939))) (.fork (.fork (leaf 3940547) (leaf 18322358344)) (.fork (leaf 19932971080) (leaf 21543583816)))) (.fork (.fork (.fork (leaf 22080454728) (leaf 24764809288)) (.fork (leaf 25301680200) (leaf 26912292936))) (.fork (.fork (leaf 27449163848) (leaf 28925558856)) (.fork (leaf 29328212040) (leaf 30133518408))))) (.fork (.fork (.fork (.fork (leaf 32281002056) (leaf 18322407502)) (.fork (leaf 19933020238) (leaf 21543632974))) (.fork (.fork (leaf 22080503886) (leaf 24764858446)) (.fork (leaf 25301729358) (leaf 26912342094)))) (.fork (.fork (.fork (leaf 27449213006) (leaf 28925608014)) (.fork (leaf 29328261198) (leaf 30133567566))) (.fork (.fork (leaf 31475744846) (leaf 32281051214)) (.fork (leaf 19933069396) (leaf 21543682132)))))) (.fork (.fork (.fork (.fork (.fork (leaf 22080553044) (leaf 24764907604)) (.fork (leaf 26912391252) (leaf 30133616724))) (.fork (.fork (leaf 19933085782) (leaf 21543698518)) (.fork (leaf 24764923990) (leaf 26912407638)))) (.fork (.fork (.fork (leaf 30133633110) (leaf 17517445240)) (.fork (leaf 18322751608) (leaf 19933364344))) (.fork (.fork (leaf 20201799800) (leaf 20738670712)) (.fork (leaf 20872888440) (leaf 21543977080))))) (.fork (.fork (.fork (.fork (leaf 22080847992) (leaf 22349283448)) (.fork (leaf 23020372088) (leaf 24765202552))) (.fork (.fork (leaf 25704726648) (leaf 26912686200)) (.fork (leaf 27449557112) (leaf 28925952120)))) (.fork (.fork (.fork (leaf 30133911672) (leaf 30670782584)) (.fork (leaf 31476088952) (leaf 32281395320))) (.fork (.fork (leaf 22349316220) (leaf 24765235324)) (.fork (leaf 26912718972) (.fork (leaf 30670815356) (leaf 32281428092))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [3644650234838872628229737811968,249914984625692740376979467474434691078,2436488464164506157716462047242,36348583872420101510567642270797848,249914984625695158228834904699001540634,15659842670925289361162544214577180,26611551472501694385986224773140510,180786690887054981592196098807461842976,30402882629360525217825,43567507215594198805125342282715175,252573765135816230549585931142220648488,30830520495764038836608480541315116,252573765106100831984798803976665862191,19180040270022906191279623248289334568771031091,32886730854116157514563312765433374896712696565815,249914984625695158228618696732784169016,204715716399240931661029344854877540422,43567269502090665129625028923592777,394962878879110279462123738504230629966330279819988041404602912851,4753999269073820604872522731604,3169205089899514502266808701013,139864739926,204715715240452891677689824394535899223,140940972120,145237708889,3644650234838908665822849798234,252573765135816230549585931148931764315,337644682622678749505226878858565652573,2951377208353343733151826251870,146314006623,139865002080,212692057483959033993285391561339703393,3347527697054309484932488564834,146311647331,142013272164,3644632100508856551023087980645,3288099320137791868688260272230,3288099321908733349556975439975,3268289863133344097525284802664,26854801702185222375792807223038058,35537218121318102752085457021636740,212692057929625910616795628322530791563,6154882267793533346930356730734165266135311712500276596878,162180745131974368052331511499049046163,143572283357715561256266606173534032134,15057351501778663277085218144690568737613636254530124629240409743730402478592261984560,26611640623527778859129845882032433,220668398984603230484223859161219600692,196739374274607258476056057037340283189,25962752021863400093065534578921786,24015492156778941693797094019338558,36600988642528737661247,35537218124943994551041024373494087,15057351517157300128916275349383590184079999016292544467645797155220862854643224514888,123349823302470318677569878857123198833332998275819338204549565952296581052153608578109777,24015571433298488652639064568369494,196735561181581219780415100482062913916,15057351480972272242254964279517657368865027812145674259633120892890367852170371502503,555518218261221851509146882876140264877771941914637174926345549565366473552374324358654155548629233930669,18256307991079586290118074320982446,265862476172014914599720371987679809992,1010481752493836850606652447597553244842663921875512018584297791410432460042325430745794974163,26936109646286007343011323707789780,2341300876828104719811334990829858818789845,43162096766047774152942870219264470,1010481752493836850606652447597553244842687868945616627962280931616311262123270326453935378911,24989711368122979023220606944547301,123349823302470318677569878857123198833332998275819338205117483329556025977158761472692728,463021675510535588039869669399920501785199460022766543363830709097750004832290205755370150588396673179574733998494207]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 220735144857311124087438688943423753395213327248317654573566083166050660411750053410741692992571466008717633334665004002710658859069742743118060891124974624412183551348922951075288498209601375746723477013406024678996689075913249355368778361796847192969360766423285264640814464670952721901337168392609353495584429732202367868275026577973993254718795467180104053427498859768695117400644736128763542863167793046195955206862060578940767298759898888549654277395445428878903098209354867010480803796348141261987456004551045086694762063726664829982176265315527584261818345586586123901835199987106498586245224831924534245151238489491486810269271581905477712882399169356329220525190506591562966829665911574025930530110052727707869204346563646014599012107248425792925911192822282316234245130909601665981881460060139676531637329678112196695835179760513559516721489459711061416468610306868798265668464172086451965364071726883937911781206676092173895352236293359566143669437596728645571466564002427423806468220834770785869124189581033421052599740910073472643798032353619537604156568744612819956171177477512018840166803185766113666128124132044817961795687770297837701077882920820422374521352758965864425154192368233481449308075161855371167037666112330778945077540498588776180370288799068524506936601686228068024058807094689904055840771652977944283387627009316177180045365671110419775353445177905479950907826803519670415434799311803284383424301229893673884122465776055569346114326929376813072768945713047482476356676340338171422967609261892122601820272994520813654364143307390857188143441236647084020653132532428078946885111931320718712688093755344406656718915413113125371227703571484323737254822984603058398418671521186638656674629040126046600043821794460171745579730010076176099032849468250229186425637783140498591943586930445654610003244332925251963424230135122058788734060983191211801968777043148377597186545448588341839613012730117084587487689513954802370462242961649388060897252202106478071681061129389305925093523304134146042026938822330191774346609931618182921567540369642417749232760228470830632021756350926142094985255817853231055854176958617255364800019525381509441275201447535094835122698710967952440601974055822220702511701861212455521058856099847465138813001075355685912442521783950189039450587123596683910644392912857879651967601671797521834608194202308616563898152559190190187948392652019247206896411569242762581502927830108285703615989546833051233839660725705427579285141279113938471703253814245965463497013923661276059097618002578031080365777796581245137716872677771293531583460280567360002270941405410391620334567167634205232793186717600185644092635876045398625204393519373495577627924581188993974219910432043848039239945633105650688812302955451050594079289524755807867243605650134594436784304950771690889383514907337198950528668761022700411434735042841803371506508206270632606406777288540814880684505516800188490454137124336020274216225065616170309112572606697471401097061388849349051483673692174693715635140396025961811917091661740829759187363048033606947269926425206714574210151925254967190737216041938568291686715289459842015301058192484759655401732654368618)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [751328401830199965595201289394025873053751355124290102,43242750948432238402841872903017018,180786690857339584946068513693184037435,271180037251692689122488069898568995545,271179793743935201531046476141237637850,30830530399284353119650688324735707,30507200271690417996945696361288416,265862476172014914599720371986606068449,285803329829594543882776625237187826402,2911758290802637286683556647653,4575694797429831507103958143720,265862476172013705378752852179152278249,38944454997077333360948870497735404,29856974723800044570451421764784878,25962752089563983969351706162402033,271180767438245461506337321580575331059,289791500535351403257753963260164870901,180786691213871151963536491380830638838,289791500822561956476607493682885169911,311059148824479106845913790120268010232,34887794776707811614253449079100154,25962752089563983807211123655054076,41657524977320113908159717963498964063937754141441,42594189297145527381072347183256323,4575714140242945341170752361225,244587769029903481316805628145456157451,206045106198739534249954757431967027985,23447356888771741744569669006988054,41945152189828673927506035142103831,191421813670335937805101588467052712731,218009618434841479800169116966624727837,150108358854761067398768859208227101372969974168534517783946885502729710956122229408628559966604727071,30830530399284353119650679734309665,30831451429092023611837186733151011,249914984625692740376979467473628992292,24015571422417713554258430401975079,26936109663212001835288658740384554,249914984625695158228618696732515275563,38944454997077333451023074685096748,249914984625695158228816855116388406062,32453915510862602248077773164024624,25962752096817538833002882751959859,42837340469862738669863241236419384,5189572799381311270169442849593,43486615319706200879726026239841085,149834952514175127455186886407105957831409287197527699311195427373292576570998306782511928686065849154,150928577876566633417373137520664768514085871912974305529408312676497553070597994744123685274577376067,138791326532,138790015813,138790802246,138791981895,138793685832,41944676733798531495709248820712265,41944914447302065171209562179834698,5120248157181329974775091893067,139867362124,139865723725,139865789262,139866313551,139867099985,42269195287456958222492404841288530,5159862238438462143571863868243,145237447508,145236923222,145238233943,145238627160,145238758233,145239282522,147921108129978055474396356981109480007616804737641305347521114896319757956922853485405046789581673307,147921108129989992021360946958378039136725263945496138429322878092683867696698852849691354656170677084,149014733492369561436582608094668290690293389453087911565734000199524734456522541447016803378093200223,140938351456,140939400033,42593713841115384949275560861864802,142012093283,142013141860,142014452581,143086883686,143085048679,143084983145,143085572970,143086752619,143086949228,143087014765,143087407982,143087539055,144158790512,144159314801,144159576946,5318318563466990818758951768948,147384472437,147385389942,147386438519,147386045304,147385914233,147387487098,147387093884,148457952125,148459787134,151201984217152573360955110321785912055646558883981124002159770805934687455721917370240316555116254079,149531693952,150605435777,153389234941935585285327612548903533420999728314874336438585541412344640454921293293463829732139307906,43243404621879115461828206064210819,164834981778104946304777385899448243076,42513000181990477314493308056507269,8762595218031459531729805416698758,42269611266746657269405941041075079,43567685481380364176538565123380104,115651598228505712549790953035593552777,164834008103592057617981470024741032842,43163225779453746131677400647472011,42270799756893072633023721590887308,44217594224227918884573400583508877,44542112777886345611356556604085134,43893095480028267547037878207058831,44461220852975272587126889360790416,44785739406633699313910045381366673,44217990394058842542234905365320594,25963197756440607443559670334100371,111011252149274676261795721200983409719200459640319824628930700536741375966017158986042334213291742100,2931578632419250345192301826965,2931520601028285667213412930454,37159692081219339868212979138925463,3169281252668872081673844429720,4437086614293784211702045217690,4437010451524426632295009489819,4417277155666058984252578403228,4417277155666058993050818909085,4417277155666058993050819433374,30830500683885788332523516058833823,4952064843050818288247934423968,3763492480381300689683561190305,3644650234838872628229737812898,2674044787859293618926168249251,4753961791930654664802058638244,4753999269073784576075503768485,4516285765982939033117443494822,4516285765982939033116906623911,3406927058127680724413459469224,2931567749578026538715247285161,2931509719957967308410813944746,3248480404358026903089242706859,3248480404358026903088705835948,216680227991626146631373964474400740269,3347527697054273456135469601710,4516285765982812925730270483375,4516285765982939033117445460912,4516266421989107470946063881137,215350837716757361801984392577199215538,3288099321908733349558586053555,3288099321908679299764377228212,4753999269073820613670764811189,4753999269073820613670763238326,4575714142308998702820921643959,4575714142308998702819847902136,4753999269073820613668615754681,4952064843050818288247933375418,3446574990340905884941785371579,4734189810298395324043813131196,4833217762395335503453114078141,4595523598870706597417238139838,3684259480983130226464554357695,4437086614293820240499064181696,4437086614293820249295157203905,3169281252668908119269104423874,3644650234838908665829293298627,3644650234838908665829292250052,2931567749577900431328611144645,2931567749578026538715785073606,2931567749578026538715784156103,2931567748397308810611199841224,3248480404358026903089244672969,3248461060364195340917863093194,3248480403177309174984658392011,3248480404357900795702069695436,4476666848432160529054062220237,4476666848432160535651939324878,3644649025913053013600563106768,24015492156778941549673108507726801,24015571433298488742719854550979538,26936159182022499016046890506032083,24015571433298488598595869039924180,29856974723800044570495403303637973,29856974740725743986881171750917078,25962722379003041012127721604518871,41216391921713714539212265485669336,2931530272877618485211369182169,24015492193046716318264766279848922,26936278024265237448948147340841947,2341313509524280540927540774751361975096284,25962752096817538851015082238055389,4549711394572603867728902718383357571207631839,249914984625695158819220811252663849953,34888101768912445249870628528559074,35374939035030261663501614721930212,3211666669366701461346791100682493295813825510,2341300877963929563555027456287184180712424,354244615838900883189965544579389297642,29856964820279730287409215859889131,38944454997077481061004461380473836,38944771949623418457329287430149101,111284658489862605741156944676889322137951216770179997037389457238953045220333306771411201074445521902,2896563935180329289225474785376220488995823,265862394982955378107340423002442961904,353584789282056866021444330250694628338,36997254537398282319101285043016691,24015403025096113002293316307948533,37484250253796350409202527268967414,34238985495089327314007140776121335,10073601439647589933701848672683106502562365546123831190034971988551003877318149875604667452540524702763947002,2874789851868243486443135362184751184417787,36347989610424589072672802137445372,7239193286296041408552439719342690710681761271798246263823375567787007]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 178852678983547374396938522933375845397874940530594291898635349762404162420748667262182601157561980385123391682349725364247641655595790450324122910397660784657276732133571244895775799684238588854545482210487613749037208068179746911991421083355197335027268183925542965032041103181921926004261948251708815649293077181877872439286638696550383281967276609641965533665184010654632783880942468161390522359779775257575779659110599154738893253941937730941110290343365331878237873392591522667654706251469600463719948522649057393384723816023519677450614218117882462219688639889591316910358242391425208792579202293491108049687933979367955588467955750417172856411136162892767280958093630717096441207182718066244083603651409910588599278863193234944184603394674326289916227730051765602833821612137517692448434360070821117260608855130976953627440896230198981365218333516200105216966679095707418664420597939098454195114240035622944150905868403560670246967120620976432246118860796657522835786025349002824664490233425838454295029414573212371005138892746773249760481896587219250830348713184441697569362543227257676547635903307480171610683913102673730325091113075966107320685032001726894501916640541187606134396848773304628173303870026548805995276777918192312819510305887275672005826911155607307859279736427881484472734246105677584345782160466609545935832620288313661621831919821896408028560943036193298510821499193047645366102933556119543061488380230686796699250258217794528732173647322469412012508757107680480581328296834221180205233258277079277183893253249281854814255328211635696826459632453098499715876077444668655242923519065737120840241795908158511873940255664227153910669675609958949146832451342752851672250021900671571575469830391520840052773094043017825756998484486774458740261349255568860454774571982524611495147238237878453410362900268601008109332842218406293355311974535863169370640137181699105271073572173447168738034261828274021780380099049296370150231227152710819843079129136723525974664825010149682363042219800241531977316791742406180973262005749886032204560917987428437523673458428726385605567288328314477339593835940540155189672046234428767640800597443318194757518358012902761160174495736751683399025069839476737719817909690575324051990331787075367142896816377866539667946143736316056636571505608074735642038958453810604381550370413072887381833887191423310878339500234744092715869454818135546113067664988010041517484884277813581552344237680115050912278460961993833968907581193430444197258959759737081723431460946871921093090946602939598204457824438599151151970959986156318618394783652252505047672012365150810625117095591585816030087957402150232579096690770123025882717599288438712192178281345163948754123673953502382183879749313002616717494721157095514507011624896850477175682705246499618950306425760108806284269242418048530142766865036682496760147564168016274387302503709354840375382713474567112654061354665457626482332220858862313031566164593894494003452082767661878400349093163322855650448479731107564676774981421638613572866191868647362214005212241699025144651846712593806191922799449545370583769655820027502665058244929466771101940584876697607687497870274192492843595496391465920644250528069211205266093218016573779946407768805848733875949748360036163183778867082488312330917012279431104704609996296730910856683479136798625782894481178368906383206573662553936106418738613100460667365655541443122569142942653598973244580603258320345306602082200393820726701845558188648648708361614150304692076355500965801259412697750933897150864987475173024015557174841793425159693423539931443348949878088303773066408462598436041265980849209052967929174432697258191767191367302174325624933010205657723779200562437499952389599328052114360867010639470951128284891659101117130627062181804190962214056932594946239590672271676551996646192373376930772823644325709)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1227447930996122647595246490741370969251267875303779198585649613910193090212107644136000319689688191439879,37484250257423127868046414793085969,3479275619725248328983523385117586881175983124,38944762012251852933385782236812309,253903155390880393487528392234463106070,29856974733472189069188997582427159,4753999269073712500876392698907,58464347726363382975652953351218050100584639697949,25962752094399687247816819930993694,1229687675738231193078838949302137024238570012954569234070198883219737295340878585616443180936609161909279,38944762046103104012139907586724897,29856974723800044570451414247576612,212686865177187307444816908431369081895,26611383109028836191610010159289385,29856974723800044084053858399327275,26286993318060046824709804441834540,265862475865002155865607695309296112685,24015403003335005581424214561461295,4516285765982921018718397142065,3288099320875715681430851163186,43486476661956663344217073532376115,285803329859305104825625751834766808116,285800814810789183522546254138406310969,2931567749430452586125570872381,36348613616830967416983647238526020,10073601439647790182486466258003331035847318949862298847445505509307475070517178378942953991134211521307055175,29856905399157844589200008952681544,41216391921713714629284258033079369,25962752021863252519134941309998155,1677031148742631301095789977472634523882574,2931567750906282192812317611087,265862475864986437616253205729169937489,3248480403915305045320213468243,348928272010818129802198241841128772693,191421813670335941789598308388315862104,253903155380974455616898176337311634521,30830520495764334128664042811561050,204715715527663444600999124053932512347,1595459959802725429652189596414422045134519129371415645,36348613544293647046401456796636257,147926214567704875831777145934131110109664723682550724469857054851166573004540025562740822452398560363,138253991962742876746046859520825103469,150108358854761067398768859208227101384489309661404732843440549430345097244327376259059640181150815343,354245183993966258135752028319805183089,79197344883,3644641772358171363418626856053,285803329829580036330057194135986017401,271179793743946081863423007803809993853,3644650234838908665820970751103,36348613544293647100473241506714752,993845963730354090201080174089524756296421469681980545,249914984625692740377231666862328910979,22068687852419423748623281525494921,271180037132850442251912447342781666442,30507200270481492141302270972925068,24016086405474498940258565040116878,24015403015424706445376282910921871,30507200263227494501776518104749202,30830500683886526400444848045200531,212690516020836410021160769758677701782,24015571422416532836517127920325785,353584464743682867896637870471059149978,30507200271690417996945697166496924,3644650234838872628229469377694,29856974723800044570455812294874271,289791500624483086086589599843102626981,29856974723800339790473561267016870,24015095995414188626730668753360039,25962742186043669632272908510729384,29856974740725743986942751649830057,289786957275600183955413381805773591726,26936278024265237394896148203345074,350936555684355638941192705867319153844,3169280052597579692217973642423,354245183993957794326849152608494523579,180789044280397931634582743388680099005,25962752079892577412450068075025599,30507200263227199299773161467581636,29856826167368552865974546345759941,30507200270482082527208815776765126,212690516010925636152086164764332397767,29856974733472189069193388112516296,212690515951494842859830994535776785611,24015403004542750683273349849846993,214361372244095395102792694490521208465011063605333222930266259601055613750962826619491541,1756048361423629476682077753284451294212181561387516636979179767690776996434454711950454658266,2931567749135250637747737105631,36347989616469513300632327317918947,28315135193648142646317009315632356,38944762012252738467188707616101605,30507200270482082527184613367518438,206045106109543777467506034965490144487,249914984615784383621548203806133359848,36997412994932974555168432090944745,26449272401929003310474641363014890,2931588303825807262225699214571,37280196650653484852826853032289175148751727036711013488976927948064719567977524228618459022217571725114374984944,196739780002075849433127916062397175027,249914984625687904231195361362805298421,24015571418791378817263514471896310,3169277634155644630609611986169,289792230989302851790598324310127547642,27748455833809861944499745350948092,271180767418438420582623331999615292670,265862394982954168886372903193915430145,30830530399282434532166232964994306,34888101777375073651259213396514051,2341300877396022094652780702639967132095748,265862475835275876673440246468148991238,271180036974392908297564157524103140615,33103021987555305858152680596968713,271179956003212031039557772898600752394,212690516010915964745421159140854600972,29856974733472189069193388112516365,354244615838900884223001227105633670414,3248607357655079649977697572117,249914984625695158228618696741105702166,3248491284690277327364642051352,249914984595977343288292189362085074201,44785739436860976929011275919660315,1617106888504623029589256297393687820244260,249914984625695158228618690135445509413,110886008230039451227334427146307847357359391456651295642129723,18457473104973879875411231163680544958878753095281983623315726271703600148599202214186405083583826,36348613616830967290882857672152404,1236406909964833864437476259863644746363754457292717796725249570314048257696828287917523829662774619903318,10147103149140785816346203165186459333851762364355038663973095374923773224481200018551031652259406072718136663,22068687892318255800852101250422104,1238646654706913880972944263756070191654227943449778960503610110046956490481781828277402464773871335740762,54455112777958980425051,27422946905149826026989546490664284,1426203646406363384273394832733,21905774902143333542426947486848351,23853123972658047252902510973785440,2931588309728765365812755436900,29856964820279730287409215054583141,25963197755239945819331059543709035,24016086405474351366305971874010476,3169281252668745956693143197037,3169280050826692261144004302191,25962752096817538851015081432749424,5268813058533514346204580943218,5427395123654208079483262866803,5397655544949697129464526443892,5159874335076400882013458011509,5437269626206829298261298419063,22068687852418981315028874801878393,2931588308253061875310080955770,24015571384941455814010702051972475,29856905399157844589160423312758140,4575714142308980675212971578749,26611719832346299201820073306658175,265863855375866753692341680591165986176,20121338831472439782021949282227585,18457473104973879875413946476402687848930042981284079736950585127416284044307648229047377774876034,41657524977319446616675792362226858838780171883908,163707363317855402327695093332853109212567240611206,32887310717063413337113088666322112093838343509383,84326623697165274500297004174970437558505087082402982220998512153999384397419768037533111406348105546069488801160,48552154674371923907978,55635704398676391728523,330041766593454182076880268,27422946905149825990960749471700365,26773830569670458164952863059580303,8762595218031459423623622881809808,42512980422099431470921939364713873,41945072953197184699051416328705426,42269591506855611425834572349281683,43567665721489318332967196431586708,29856905399158139809118793287374229,29856964820279729801011659206333846,38944732301690467110166838530053527,91714892801540740355956259979051239862490114397592,107872386159347065404812297706829627713147262336835170689193369,180784175838518508550489500568850273691,43242939167307185580800907216590237,37484250253795317373506799905510815,44542112798441774127815972010235300,21905774932368840270103697900541349,3169280043742926342063968490919,2373971973440353332822661843203198518171049,29856964820279729837049257687160236,388070205934956382462776751,33103021952493062383989320865027505,26611551472500956498200064340235698,249914984625687903788257317617523234228,38944762012252443301253734980392373,29856974740725743986936148138628534,9926817528223991688565890060183352991449905183554449283923200457099734735672516493512708615758540189319927223,43893184654028370315877685861258680,25962752021863399894898354881598905,24015571384942783979584009139688890,271180036964461581656322210144965105084,180786690887057399443330880924664698301,30507200271690417996972081419130303,25962752089563983933311912147686848,5457522663035050477732471400510070605427185340695817905089766445219563465695873532665551609108222839074150388427521103299,289786876145961771415217476801295685060,2177945404801116451703865372547618703939013,37159692092101738279995128829875654,4595523598870706588606110537159,36672854840491326939714692990801352,37159692092102476149758077211940298,303081509101033622453000683732127028683,1481004571746467187767210688394810408146380,13202983128245516506623520665225158532456879566,4437010450491282843585693619663,1481004571746467196229691425695015607834064,249914984625695158228834904699001148882,30830500683885788332490530710001107,23853292332503390064619897254680021,24015403004543193477223899436586455,343610791872621557239770770623390914008,666201496952520806168280973314643621365889622515519485422347693261656023738990619300512062407496150740081184556029404,249914984625687904230979148989682456029,116933333969616434252208668891460359412122296522206,23728934877907250036687133182407866278515840480,23853123972658047252902511779091937,30830530399284353119635293014463972,343610791872621556206735088097146541542,2814896166957044781165346664106196923913703,29856974723800044570458016686970344,249914984625695158228618694533759931881,29856964829951874786137994779203052,38944762046103104012139896580642285,271180036964486970131641859677476361710,36673023200336669805618211311752687,271180037251692689122488069902330762736,25962722369331634455210688206870001,34238985495091836323404952289514994,99063469555,33103031856013376667005101714085364,265863855375867962913309200400767260149,25962742118342052648240021454493175,116933333969617100732574493059120497116948065424888,38944762012252443301271327436412412,1486468365370321746775119793369729260951037,103857689066296004630471642159455221472124500695698817558058494,249914984625695158819220787058845586943]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1052486214843373193780804892206125628288560358916539519976169339242101306716731715527713944121337784186029542070522323293766434066137622121264526187017214331787133034500072253527276881054861663274503499870419796451776418388239321289927832943355765663354033714775021026796482950068811694870485800171213698915606229024792911340834371156259124028801111542085718230586395394524117156550357907946772336663660032303011275968841723548994544871745367422370386002722113914518880555660643977900919866912764947681185149109103369610418825832410350068295109429805398003852618855743772178297233495593084517500322320390533638171289389709141800929035619885146158278880753995776436959488741052270196252105979952790136969945616151157388154161412970895471115406942225872833739686133786505571254837737795934694185746241184414372123197874648309674306315744857986072625913352713707515505843950855158478038659991783359848403943277278754419832378521269602618751996094342594895491059356509455800928181828387954300852470743478589637494126772453678964549483597348190231078342783718354773080123538078597595139862650309968295538350682590098475209208343192439504371920644973838414430894103587280535746690865390359671699152431791902241330606412663112317777954637787233218296960106756911471587502975707170363970493081973093496738915662599200915606253189635022216646994069024585427564245617146610998474300985417368486841335523443856812540073854237040737344336638382890948150040375279370806579487478825056288855362061141999373895659819949535451963617919739911252701818699424513936197959685547254111946929348093292192128782733113267391704017573459432455555435949159701361496098313388815455431043574670899007200243911132088579750906400995343408687180888703603909400534596498004838428319056976117601818994623724973631709461528299728040628465662756006491468044344377195066929456516779348719669249853328043205465357405889704862494933649649072884224710729944132701266771077559268514749746150907546261371571974872108129324255364987933916749914202650622107666349466670142703111027819972124491381187423888745778472701388809675360109900383682141920514218200628834115489112138445208803642572179087823623391114820285086406804721918377062635425919332274107816547223700118091583642876595184760566430553349188416764584923078106766573327667345521909631016094182728237197566229745343111973266923480480350278872736106552737117352181805052852856950611191038724309551103538655538692327717090383024692382733381327108202979322200122998041478613167272509751139596026127472505959459114753702506416497500262353409876833449627972876384915701670357549563742695870862579434992748087156362502291992774890596510962674762906702391699476924544470583168923374205048471500550251700433827487639404610752444035240676307838282811740475249184340820863094213756864357927114068178080569640053230206818049437416342290454191252276013026092197540586397243506123428803019284351671846741912686813939289782654321051942215885910557999422481404997039959820229514706320301404161020632597488562211768060706828871739793736320850964124746846795757047597435719608029069115805423134216693341873376363251114306961503896401992500843975108398872014173099701231677027277829227303243007884949933507959865430566169049525056843690088542279766701243017249404536519182901635720002504198514269835860056808671229412459378836727082103046068256350306192113090844856599430173106055397165870430448414722333259372448076599210153003533975442415963043970192242304421835555788235681339002425182420976225274084035453630475716028719620623826254178539378045241781548836821910920490126281133421391674718637357962967787647892126561453466220123448330568809208879861836620538958377539677389819581700505826914241284275628144006077007974928292805618865824155315390209258518755185974043394483092260301393268511587497520971499610083074265375394556591575300827297125314807121003180661722242407378701619027421147303086531026815351647578803208072800203483992458839771771523504174821837314955089571391048820693529077535421456310174144239559230647820804087900537480382780115479281033649587123359224881601971856)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [249914984625695158228618694541545477633,40567315194272303165123300609857031,40288013329350044784136,2297891170954439507351533884943,150108358854764549936381707678483523466620909939166699041689883785167429066165053912415107995909854737,30507200270482082527147238024844819,13651302633187291902980305201530430494189205098157551094721364347001056652983972604345289191560725,30507200270482082527184621958501910,36601943370459461752344,249914984625695158228618694529733400099,249914984615784383178826339443792975398,36997254528935653899748888864331303,16714508108865358656111707921323561,30507200271690417744706725779117611,37970849813664483375029323817424429,4753999269073784573876480513582,103857689066296004630471642159455290829407697806589199626081839,180786690887019920234345788377034659377,249914984615789220062696418677903103538,196739780002075849433127916062397470259,555406625929409567760572181243700776638012,25962742176372263093368073793869373,47371563053654512604734,2941594590952405942802891413057,29938936276057447385418354583803460,29937381323014864230424498669721158,29856945022911246220121775510394439,33103031854804450847416890883315282,2248360270018290800717692245589,348932653486757012514218377358037030487,249914984595977342550260259443453892185,33103031852386599208192030580414043,2047303560869049836955566964098543774013022,272041222134016236046521951,3010956639023573810262206411540587285583456,29856905399157844138769668881290851,223313190499471554661589574957163983586819274319685481844194611185132484697188427379086951,1236406909964854247231291930932917172311256063892234519490198331731842829484504244042517482056616712967784,13167719555614527817531649824205329782929833043260092814953,30507200271690417996972085445170794,1496748683559338275923789573420080080966150396565919347,138253748573827632040485981406441772662,446099678294150901181552247,3169277632975053034082530236024,11195665625187754118371030811754408379378931322,5358054767337447548324912797308,36348613544294975482219330707953277,30507200268063640447992424303990398,4753999269073694484289868011135,4753961791635416667837070055040,25962752089563983933305315077920385,2896598495838287357994034758253653700908674,10293777306782870422399536642452445991028453012988243433526550340473064598857687747513995421814655764876334723,4549891071638355204385110300131858758770988677,45059669128697091168717639807262762893453057563827810469058168060319110791,239227534064584727210561806897862250470033871145200608802289458445713588601589495396144776,203420261043080088975374285031291149982801028287791573146576052109406104816687092357764745,2060145019929749903983484868234,2009142084206554078047524597867788462298764,4415972265571236923769334239126186433024464525,106867461265703954721869399447442700414644093324306237023655566,26692918825630383984359632103020176,26773761234146154865581165746689681,194748884720298308927348689736665649560902680286866,61480001451944706469883835330980357072279053703474945608166253692870041210668361741414000864343410458789062743706,26043871814793216247707131812812445,26936109643867417779956117622101663,11061866597186511232567729575578131291539871392,271180767438244252285369801768826574498,4549891074962398828745003356770494242674022051,36429317316824530308452022712276647,44217594235110612588481478073161384,30830500683885788116317751817442986,30587131566011190422671316100880043,252563461602398424272318147175380326060,66690969631197032296141588486259545276733544048763995127125681,4179560028158991884237173528242,36541956938209240966662420811063165305217582470835,1069699889406013868998261839542,666201496952520810269376082282790979564331298361059545459540376186429342037310506319173935906326006784168391474255544,4550805254933551569299318816227897205525324026795460568395012061483116014602357896783307528719251180145972922,4753995642296361760984998614715,297767599082865471426996172892670826173,44708025655583434292169139492860911415944251087162270064731570665464121035083243181614473326251243328065408138192331840001727,67492270463844625173546656916682862998056144094253587022017841465031175061778375504785667987552393810864152614595,271179793743946081863423007806225913541,36429148956981105958248067685848775,36347989618887069809970804823987913,26611719828719521742976185782539978,3722376512707280374873070217747007914758586334556609072179471017806246074661165740654848764503135916301038980650663778002,1113570717251024817352040514649309131933785666025330387,38944762046103104174284890556077780,3169277634155644667994081367767,41657524960963959850114272443703956408225908233944,311059148824475478297567515156626937561,249914984625687902164925800543048963802,3288099321908715335158465959644,26936109663210968817620531005495005,25962742190879372658496854553040607,546329209269126762632302446688593689638892361587204096438724302563,676050796047817047409409765907231624672885131516027370091491783148091538457165519589589271681073814118336949578209005,204715715527662235232439632857025091310,3248459852176353591022632310512,38944762046103104012137697557386996,271179793743935201531046476143653558005,4753999269073784576075235333878,2548196547413561376236384886320862102951671,27423036036831769076487460338374393,24015571418791378817272311907096314,371667483002681951735657401381662857475960898011001760245210801562269302614931015993146651233479074484203184151277558239636592383,4575714142751846661379248822016,2047303554053694736208844363703140285191937,185630155584802529821156445478791077765416031262466,29856974740725743986936147869996810,265862475864986437615046170652774274827,24015571433296865213048790492387084,249914984615784381850372540161284413197,196734181541973276900448600354816366351,247254824872092448194203555219161880336,14274088619337862504664399796668290998189954836,29856964820279729837040461594138393,37159692092102181001852897859114778,13070103765463135331502226614322835946057890073998031689501,153389234941935585285327612548903533432519063807744551498079205339960026743126440143894909946685396797,29856974740725743986936147870127938,33103021987555305858152680600639299,29856826167368552865981135899105092,29856964829951874786206173628897093,6228501407577807206398004583455540034948859220583401239696145290565449,121319354978374359577964099074269142554329829447499,1677031148742571843706129654745170036004684,414717572207698377770359319216460066133440271612460179298324879185,289786876145964189709578539635391993683,5486522377953713192277177360387315661870831444,2430953611362396511362986670682583159193576028837797529155672148739315208894388055,33207904660844987029337,1633826202843560311505971011968369470070610321088337265381210931503401048789677860895875766107,26611640623527778715005860907849564,1159815908566342449315311935247168467113827,7358099081870428800956427483524859335433624271805824752566229547278130582625088450408984048108348803328874342,26611551472499923282298785941788533,41945241321511058780127383565473722,690848944073534308661081900629135630277836079998785590751258815922939313669164444558790152283333085543918161358854083,147720240860885628545284614600219008593436884034342810670007438621991879220755908786231236,9913337553980416713825657952493110780808626814768939970493646613250737594695174968113845843892184,18457473106467246055763527401434091237169630861596121282221412042295123924555425771881343936993258,365737601549141183041867065108695882642939378839113910772150372576619640561072643958071634184478806145356211433871354,6471005969493485501641119339143233385474542261644783985888884921473023]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2091156594264959424951898346741691580394174343474416467390021585807401147923274734731990559197031471810232818465581354925272618277216152888866793948476744566983670063971653722714618668973924021577415669376580564582892640018998738653202764394641463070507046719981571780912926534212013427846183177094569654951283457538065822405893208728912774264366530581255741700030596805365640922491937409736556098332912509410804029240445555102524942998561204908332764974407532729108825626541021356219379395597663846127081814867479921942009123252682188514259505782282586212015819629180398076147502806673754010179882632540774971605448671500444728333091262829346053493850546197627611579530498330603824802031145512142220625679986096336623256816863473222907943969002200734501880388567032687759333680912127246699558736843710521221966615180670637591487298324967803828792841754392362488556778190643999260901601424457156308817584983889867491914394690553833545709760728092890277364991521727257927747579911917802902219276795681543310583779073367649916121202639588434953418254117649289674540789054018780133277759301644565781743840498890584487821414319613723114328918211029484209746368703725873967694868456873454543349112046343726924673056590982377416158596663092077368286722196610960720939586130890077474131337597382294917048083731642904394549143162695816471043095096956174810510606057799674935470885502726932788859304202397317726964639076923326535683815586403083790165638908482364202454327000015133635003482725560616089329229755369028895659388478139015472414878782153464416643020159493932320030399252729978798459680108615937349512845648344507658105941749494394005866538441027537797490661096312754757066375589023320723651973468115613075259859434470008380402175723957149460724745795485063841302914647874794772613905476648091023561723251399910093932720109329560115363383621324655825408295630456821251940157878947724149820831098349691901159427253909003058083812621306945908018139780681477667432649032029501199551376903002645127608573392386292274055766923701700474401269186350544349711293542714829296534009430322423050963200509623004247245083944403123268531246077799085427909999897865134961543910165907640795349493882258227156247783982748375570596011687910362537632053249662210686376006510553487788609129236418286176317549854067957426820860081783568542601531026258347476455054847271153663082388108255204571141886001523534497032232759529183135759353291110816664873377462518666410078255303038448682371772389122753229452351163227575145462442471484261834236901648308963490517453843324755512830640266752580173173664738987287659186621440228148034278975157631226801182636691387690264874462880750190540922973875838833686215329658236771494537305321674800407790897757537375757981704860792234331760146692741311412571804498471918976884096826623211050510579818163220885629625639774676627463662607599578980685790729464293551863011130836598444132749132431850096985015564445102154271103051230845332481942010960692829113460652974439708757465578473147417709651287294430822471437240002506859184849769915633856027126361023570842761802868316833419445670455116373480900372361057780340261817550486140757568891506621761581051803489407322165904654858984801657149718174415734975415997858180129902417859628022028915188912769646320835732573072412975938003754668891722139163598959264091355829310188118556485861584962379856127299013057660389304452446325341908809207469511977387142005638054469742551951526351461302070976274307482609250944437216633332692481546530828079730)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [366887454814187672286943430155610658840,180786690887019920381739585985157634135,206045106109543777467506041562559912026,121319355060043456867103957465123348651404796467291,2177973983284185192088931761632634967267420,12132972043740226352335666283631421527484012639,2177973983284185192088931905767614252423264,364890610667298150696040607894729398369,401546504414265233750728806486720291108759901489477426010223286375,8386827364323367802919583376856981541105163936789820446824,35374374528327423139978554136729705,26936109663210968799601725859731563,10293777306782870422399536642452445991028453012988645168037615088041950089380773038164625972563101463085160556,29856974733472189105285956805892206,68633269364757434141544973068304290350602979304161356787196326631499143029025243498965263252711381104,562243742636092900487536419375548746552139606459689834800712307765242309002939835782037613081746506618993,562243742636092900487536419375548746552139606459689819826896345816620649985869773325366357698906473732210,68633269364757434141544973068304290350602979304161356787196326631499143029025243498803113872232388724,68633269364757434141544973068304290350602979304161354959338025401063664916129969048330030583535212661,8378084639252616472356564095251988568188840271037079254919190219257695855341710330026205720451190,68633269364757434141544973068304290350602979500335753256298006278152886440636666161258112737553258616,68633269364757434141544973068304290350602979304161354959337981842926857042329272222172473906136455289,562243742636092900487536419375548746552139608066750490677421125824420337543727417462564875588156705052794,68633269364757434141544973068304290350602979304161356421820917298774143654758123240313128924695599227,562243742636092900487536419375548746552139606459689834800712307759801114364463467842274871713908698224764,68633269364757434141544973068304290350602979304161356787196326637481236927434623633925474651451005053,68633269364757434141544973068304290350602979500335753256298006289451892322185710083143606939661998206,562243742636092900487536419375548746552139606459689834800712307759797791132204820366623619362838215235711,656327397247554960939472945283279988106617145229556860924614566336671481748658068094830315564723452811017479052695680,562243742636092900487536419375548746552139606459689834800712307814248286751538114184550481834722082265217,68633269364757434141544973068304290350602979304161356787196326630834529031132783939001703058364274818,562243742636092900487536419375548746552139608066750490677421125824415685002303726529219804068370098264195,562243742636092900487536419375548746552139608066750490677055750415088941042172281170258870789683481254020,562243742636092900487536419375548746552139606459689819826897104085518195534360397377265006361068072704133,68633269364757434141544973068304290350602979500335753256298006271506665292455962827264766858743617670,68633269364757434141544973068304290350602979304161356787196326629505301035347868066097896000768284807,562243742636092900487536419375548746552139606459689834800712307857804429717418237507862269436610350258312,562243742636092900487536419375548746552139606459689834800712307765240979693774781443715945195019148826761,562243742636092900487536419375548746552139608066750490675593267523191895745339014376250111465397912967306,562243742636092900487536419375548746552139608066750490675593267523197877271320046497678178597169174517899,276214968050427165677117577785002813819080436270230633188583488514855678290069917905347879573490474925164380215387784476069304460,68633269364757434141544973068304290350602979500335753256298006271506665292455962827264766861159536781,562243742636092900487536419375548746552139606459689834800712307765242309002939835780709411479641594632334,394057793502804208682740584616699058716556035777957124215123718048600318737641356707764041294929332364884862843328655,562243742636092900487536419375548746552139608066750490676324999596424154197068331211837019034005176162448,562243742636092900487536419375548746552139606459689834800712307836026358396747361031879941311036894845073,68633269364757434141544973068304290350602979500335753256298006271506665292453544975625537600394205330,8378084639252616472356564095251988568188840271037079254919190219257695855341710330026205452015771,220660610361018211777239238711939274909,121319354994709242418164930236384027518114983942306,3383881437057486360113039038023907381391629057572133078824155203541155,5871918700677219162624189028392718117185758511877259366603028141138336810408820918066159783476453631974283429,5376634038251970240016162367760629662569407653719646313755603644283587798282212078389480464688701988982872241680825817472,3383881437058172989951075434320992156407309293757137256079289809672579,26470723965069088894326656638883103237501776280295953840294935663355529594381243029892,348932166708926524136348511668171512200,2532120709827301041044719011707667201125496777011545336984762126142693421067675926242312104610850982138653897745238169993,244587769029901058889797381465750935946,249914984625687903493091373850136680843,2532120709827301041044719011707667201125496776106367446184009746886736886099225216463889838856206473190317473791639394701,1595382863628683746732840535666752228087485845148375438,43162116575506549524145321444252047,38944762046103104120243892710250896,38944762046103104066183092109220241,1022715410065016659223213390533692622137652899724859439780744360057245513855271164603132909970,21696115886713367581569410883856090192613504910596813965334935,169927744347383809050528466074904679846256559225763762712757806373544265272728839615211091745071292510901471283336946046046673307,67494637412658440328404033152695039288429802717576419407264396601482417028279566846893007968462785438291360586186,8238809272378972962606556192344471840087813580700532669579688333081006776778030037885938768434692362288077302,26611719862570182688069340421691897,44047383253947317608530392711572817669958766975435684675679272867583424579536153413164818708142063421956611013710696354519551]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 11465170695228053704331590464340587860757704818360184314594990370123224178429078615557712372591687639939851952400986223812197942812437219311107502594753837349415071500988431994097934423144742803490717954900414456067861039720356300256161636535523281449813030865173922654477465372517510512647368397353675468295918556758033511630069776246575022953860271116384152201785504845678332386944293576550601609643614555921033218112838108947920002103961634847676490806157472484120715139426062375379879996608974496402943880052074795417042975719803063667664234001976307113862815018678816934931990492906624124283666621786254155033293557063551291717547528720219628884210947142290566550416909706119886225395317873778554468742062943270644170787874827731874326896169866949358779335941221666644724414880707109474038152726967211971813654637312038185938721298952447407796176436102721175431673783474401854304101927635897975818641903157577641159593344883068953691676685122508029320269439466395025717730577937332558387705246149658866333722229563892762412437043287910193244119946212691712496420882019406472930763901520147082795294300401792459430845199932759706876682183395496809892601222385786807350205929386351957596437482121065579736494530168531531992821206847531593687370361970521656414544797845178930042499192772763351110564320744531917350994451334473913524011327359942631176481444129121578074549333481219643189004250184054226837774000061871797411781276939692034986303060406761074769837762597285117705327521142099849006265292585489412812334074412886016081601276561948598068954398679750031214943053552096120213555152526873911495410241015397903009570800900786434378225841410535186281234013976378024630873944013718610739193235004114704199902984875270791245758036873154418475797797043187268985889823792051655580024054278118805064535162426580246262024743270715282114028245173052702154822852422659369436212612515062769370708163966112310595488262311924940635547843003802897022089897109889291714115352281779374932957287881147566336073666845449788168309493483831924451529517111510118554605176384242237280547257879329213693912388471544678222580738363142072393647894886343564656489900207227538365230994811159123611720070610218005628906966661698115379172144966074552796590369811527933075696387252325036523203992843434936124013013719440880390715850900585699505738944715873351498638594343802128988590672667246474006333255282467464649372780811367259563461489518331514998209463402521912727843342819296212759020836569625096146072678442294985830589438727486471946238166217381791437365916321803715134384152624323387509938583332398965839328667323791617497906046908192016908405209713654409409636353369586824348913800003992228381059608901198425015426767262752930402006165409926705436949485551752261654313598074150947192880415342175708870599138941622388739237764920971809684644845071067656545104023079308374168645136521852093126764693581742528436463973093241663825256677605113683835768963692270983335598377706139300881529701320010076452342040307254776430634444798427961516421060803667261579725192145995787131883180953985694852850646148455807198105174425)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [8378084639252616472356564095251988568188840247090009150309817553840779408707271450195593152010906,826534443132974511129837746502824242917237791459086014131352276261928652601190489799446983711529703152496,14986306764292699813461797370736297744020364153949290170123449032590270064537183536973098027948953,14986294530635250146802486512729987307495803253282557565676369118036476605606520789414431751773082,28234342320872701009443107065666459,55467787535526520382878767672124507745596450031542469923847744035586894398901227022664846544845340860649190824863,3464766218193341770049308338485891140547385029212488595584542877981600,122767825013085796871879044061071751122306635830902830502448729263502321579432742923722442613406669800,552897130982019453007507516365315238087125788933267330711357908938263260290236007976080879144335160927642818013404159]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 9891958759707505772299378379665383472147718619270305612329881568316153784162886625426826782187397792024885232926822918374572481096504627225914060485537327125626026041623358619799529481489113036638657173299733806418583107388682860620717561879842647620729677809105725520856019200059497195515403070786669408188421141097392847238793322273233052137538876121861006616278610288849585660499027823066665776387226666952589189176263236592354309500315510226280277607620667502566054635898103729830290910539929959936645034787287008582764434209721205677101964988759192873888862347086773387022670734236370384269903939465975644290517290772126409414725756326798821902833289096384324537418374348574678911215554246368284937888338805011210612309792043412589979842108352339144994955052288913400871006640810619636160947921441835707207563653082857034585739636295356659497087845049418270921305174541636540753622843894292197001089878128418676960555773500781768533094480640533446698104136830977743585948010669809377610055514102815627299814192718540686592559537801143069304869453851819409068283732843257998243295370967677627718711764500346304192177715405160242182908848591685410437315009441527596343278395072246813120293207103392584524260487974398687438551162428077044503694172554651215637985853702250064066422009814840019640227449628737589930934612356102034240517641158962020521108535217942108248889916207441621040754732119183040710351858629590039891521050967782268129937483369916125860451316182122674789028885457422090390382654235010955135685111921549438886932565258340352175113276908513108281134247543975838370286416408372286009718348914287310542470471147714692357184938202095457659347241866369122486260024836252289564655759707911558116531539921448993695671926422198926855903555633213616089933758679976310899696379624412414043761342366370192646545129826829923283827069780085013708057612895241298452268697827087592302587478017190665688609581032742743337839750018728657076064679524849018361626489505062609466079996080725473474635358227158327755449233018740071287215763625172371123784521089964047815780034097885383985056551203928425589780554663732483803918108549665271150117791668188754301931096291373518134352402009513991184957426948303824219647581128823287294096285232635618282142854423502113084856975403204169293576837975169043813565314523286200307176389090113706631794142713890395523780383094391779325012479778159128379203727271750707360870250894669295762422424644461896760582015044758671575515023144295084015921793118590470852010516727248808692703856337088059943741730687294129798398374397001415530784158326696265247728051849947389393954856607501936595312047097096786771330352611424536669936241559288583511825303167857946139013863429580384254553137157941651585560667618330824471059675384281929950994225991442761788)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [38944732301691795527985714074491943,909404177606894830500612382688002894317537535529997611680090106110321884793503636241825972813270922402923,5394870988551284288209138282169884033500072994131864100656025532980230451413983737129501405466956716402908289,36186334459216355198997121433705603,68633269364757434141544973068304290350602979304161356787196326631499143029025241875327494804090231941,44542439653297771695887674085907593,200602340649638467309850074452056441200032125426830,309096766336340459111904176233846093894804056495478388212824780155499534793693583491706053250792895098224818258025616,199441675151801795838131227046116583261997379081412791407052340294260828840586825353501841,1022715410065016659223213390533692622137652899724859439780744684882809511541139902292895571090,895966530140486441659243347644859501795701415445318759208844300807261841677115625252153053813617828404371,74374902727261658045137432286094378431968312302923768887006884475735990928028284509011773817884875924,40888035181666563704140872127256303479648212767919620166496881684314940770989737805642203162872696752228012235925,7339757814910864930072521686128241226467423470670889866283540035669036678909451670118571647696419795501161622,7339757814910864930072521686128241226467423473962702449948081615116746025070323261385304480460470918616030359,40888035181666563704140872127256303479648212767919620166496881684314940770989737805642197116915361048181013060760,4991215232137031702165633804596716733355494722646438008605576377346024919071041549316932037669592686986894489,895966530140486441659182654075125556368558913037907201361608498363511189954582551098163831804927785671834,7339757814910864930072025880616736639284711071274144042637116074981290675518350700130579143104290028012018843,204715716399246984997026656185748167836,7339757814910864930072521686128241226467423473962702449948081615116746025070323261385304480460470918616030365,25962742176372263093370275501612190,34888101789465955160890588653886623,898205454329886328241751401797468180594924837866774844299454659101142353170185556179483335150779939003552,40888035181666563704140872127256303479648212767919620166496881684314940770989737805642197117948450778301906132129,38944732301690909958125397126061218,48102757995947779380217356520593146815985844211176406764541469488354531095903485763971542510575747709810428189860,37731538859416561285342562595349646313432575616811625588594442329579044520073295094614843337914676186921627131045,4460688102808745235149595802857950492928089254,84326678792651383087327314674019649384575231444558928123017675426629569735764148160089933776109256108210391194791,5538208121675059476817259984929620296760089790704618798987672075349420600977628070359329243705163839800473318229886999720,656327397247554960939472945283279988106617145229449012909619585483836401112856988248812820600340482004495320293153961,169927744518863810459601835827922531288499488870369062871964121074951443214073746162594840523377885130967316607191857108594302123,66690577303360200516638482261790904947753847081882024176360620,8378084639252616739178629339409677854292520862859184228142942074854555616025078092056496714128557,669741501215052879916647627000404743658670,5538020958537843167514305235308392665433070012402117793788198838707114434485688901482229675639181287735041181229932190895,5215243420871538453162667419510441420423801041667819844203687434499797321905847282402647521328901822295152470507948973232,36997412994932236667391085199465649,716786950766262104812523074754970473289277162094392012524783708635050880176838213974728086713143738342578,562243742636092900487536419375548746552139606459689834800712307857804430447594891595782688057193633258675,12316322969391562210468020238024357603378355914612300986165692514460042851967861032482528208985271,2341300876828104716182343922683954825993400,223313372795175013146725257795099880457227888017093642708544730493244028258805684115709113,343611360027686931152521571837562428603,4991215232137031702165633804596716733355494722646438008605576377435249677936646981944735828703147240707955917,4600125158151299715731320898627100051812237424498835310419827589928604175067267603673589883753460730403303686499760970958,916124232820078522953917302367031780803629843518754133913143956843939112775686229508318552621909842959571,4550834374895475136014733792635954035041229766125937948691370124946068123775629308413406977814829818508844246,45617703876608409310391028936175363673523985162876150231393097340091656206299816886990213534008456882702161153414567200660751,1023782637246504858754831955182734937719472569559653862,1307901939996445269613251215624657411476434949857551440905546477165933466756721967494489808364,122496754920541118644508796472545193653292303085129132424473383324774313518381769600943879348027497983]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1952044623857700098910852380027440979054602779955932240055916839944592785240400392265953639745707526630369250538237488231069918555783345977972205690938588011298443028421235243842041536763767791457562506109844016375090359118382039275374572190031927958392254032157052331562971508280149735861161085283385294742349014505031710462834293517122325628846036842450272651340782280256868864947370631932444730506079478005750708301304436867367180139878369946359744259405782112430897107256824507920418867026184796791509879889930921054621936461269466680406874139263898486794850099625213779319427965844584180454602955096733588338727141728285389304815241533088490442543239035605684171208638520427361716354857020135507426841409193378049308201747270542596658723541588910363603266671090559414873485057647666070087599756164010490255733457604897920223976745844714838748415984574788194459852127789389465544578728179207025715818987142114742892926758850052499415241647804726940667998450287075161928429914693240996827318037526368088230690325156976071552565136545807683320486946300098635362311822341711436684353312836426153072698122334386487735316496908727321091270957063897172114743382498654004328469138923251729816107598708677310535215667757148838163434091160735710001941203476783658099763227511259850965351714085379511360005098814071223717779648948572140392704214003926673165196585093652582346411706873887606308892235790940135007197194209928789296410917658015307274622545953791976213678428690320569061614472430053367362951387963724922832520611347814145637692902123626186546419418693144309414705820694179740810713114771124556599202068224323805548235230750522517713200139753072984611401947560273694072988862591448644227347204627839531314370180643790116089371328437329831727336887033332190346490133330409817820836281779866749385608224497996256936026133156793711645899089227597525953520536545643150550112099651027675314879096993404599081881572227054802594631017805205282022449296399203656179792891886342270346584074938324025201246232551432963328453789902176660681919433800604219959733247689246809185996201332833738919004867020242914398527508801230879420428191664157762505795841190909144119407752359889678152865051111148917148871976535879423671003640479810704181234526738684251750107897463930275449122009191870739776867510014144803024851300263397678615547272971246257070522129791579565911541643655401866304628664703131916261793282430814114737546498880112451288562256311240821565593210715110030931460831654047541669462087721342107937699801780320297559395347212301687361565081334147199304124259782336050006859446670864075902036214773560090167341941697585807318178709992759209271228080622659288029423527569767788040151477153524348458995239331231691785395258737543227730082456000823477456528710295442139573051619866237225710884964789113532151375859322385984969544198551362144258948479791385963460384469320494842660248093393193076424005701145350972468366871580423648783838926964825804287940615268725600758564322452008554197282171023346630802436000)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [180784175838539060289296848475253906951,36997412994932236667391087615385096,69180182255902004724900975084249780814504542992713392645673294757989307124738358151040622474161135113,573443287266882635338061144381891719056136970544758932978246487304900145168296448048632506255251832151562,573443287266882635338061159206897644221276115868831607371820189643872869391089912725436308768379711364619,69180182255902004724900975084249780814504542992713392645673294757989307124738358151040622474161135116,64636497778678572841267339591245143702233912266114404415005643508551852400707119616165811579595016678895536676365,70000401277695634196540660705210338254386443031121328362045250301882484735580593996978433739418869263,70000401277695634196540660705541797326913651289353386168210118424377773898487404447462314730080804368,68633269364757435355920555465247731887641826921404767375106745658515173231374398384723002271008398865,573443287266882635338061159206897644221276115868831607371820189643872869391089912725436308768379711364626,573443834179773779907430124799701027823716691850058113948856343993262541284882716658646932643953099513363,573443287266882635338061159206897312762203588660573375314014024775750374101927005914985824887389049429524,68633269364757435355883500187440396372040730712905346483845139056078657850247958841315719945880968725,68633269364757435355935375043529141969139139534788194760359836416448082566492362023833865415540448790,68633269364757435355883500187440396372040730712905346483845139056078657850247958841315719945880968727,69180182255902004724900974179624083647971766246065072265299014654317551924421451592778247412339809816,70000401277695634196540660705541797326913651289353386168210118424377773898487404447462314730080804377,131516727694116407820677554917272176923525132322624255491867320372571119314755440748332436263725538843,159655998534722322950836330032306812924369500715033134876165341450919612641201412047478300,3557360069809505171736925384356317950458707981082799881705557297269326385526382184,23853213104340875800282304516038275,111831471171072783828376874027671639747020339753932356476013202118826579565300966492791140113757347615,163634584426000616088079388017481379645173149921411916615689053266064888617301679051743056,37280196648414286990112437493661066786533487751403305475888509915795485679407117430150920374534021459764091920212,29856905399157844589162622336016228,6770970158145327195185578559104024423896318277821658633120121168694962443217732646371494918531786394484973416,249914984615784383178826343842107400108,68633269364757436205727014599736513567109335092413694003426127716894433093736108873489661111855849396,1022715410065016659223213390533690010765239290898080963735252712509800857377178218254636785589,29938936276057447385418350557274039,3722383904792599366501057208009512850537109579853045772889478553180164040461478845519288904615924333844542880491312881598,16459300282028438555052235960562949795585105865,12316322969391562210468020238024357600766983501003474207689647022812228011053380839674052148830180,4991215232137031702165633804596716731919877556036639415072820210494937986141358716718701333902651162766712809,630242471547423890449724491643849697887585309932668233768241640465546437809991258477847198295731396148923247708041927169998769538912107828378075833261203455]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 26709194239565711488420717945322582641771275394056956335097364294579791544349756474243230538408964430518594095574429968938052062796905343078538266913915314612969484097180988954823068010455688946338373496653586590656643940281863960447292557781031551450482548834000384943022739297653137549876357100692648944784093613764525778088259791646592041975860442824353422426491691040374850083181788472633330315705542784443193911146836306954705552145532315078117497799770705434491894019354268889711626910805288004763202429236946111039680616152766813761112049729206194920571267389605169048459617108022815039331304135393800676543010203697794350151770713200488305584091767581879182985397138322807728798016237615140937226662556654651406778976389995973461293929483772910969144729553961162588905502986376349903492253726774154488116556425898260686638885135037158441881243927337760192324562022751406211677445035202290929690187329686407437530606508714647544250147372814448121265501958486164561731025604176914850590755074084826783036919779986360500262770191924008505680360109536572685015206251485901367003344034027482185578075946664207743784200788138352765567871500887722483722924497424346503883507229103577786918486731179018327539965880811878894900359859207704653151863210509916585745904438701498438814815649439811508160069028739344240991839692755751132276152679011759853062636856601127860758923391309565412589955475461802932761078135190270099549491763445882180093995166695430691658990164285900433266822175314005386256912842338483269667280658517903953647558971807685542980425607390611363392005326323688455332055902983112229947193316196286014020418309156751911964830812316351146880997103760854967142859674933091242405567959413579982883816561134873369474374166205231577057147564270151390978661952487756900668752291971876584193958824898370912887629182162995379649363927607006598523525300969341751353121683279615668347309074301043843268208543540721138181649778694369851513200611927874076721719391505425944505358767933348174048532484428378433872658774824420304809811940680030376788782203069071002214274909729907310525005199655561794190157125171177447600667069036660064827217864493628309182447653180891431343697274078282341088560644124254346835037538809747722538440955360979281432189968342670179491365246771172981358554003447330918046043127023489752797859865380059625436363086452380871301829778328647753111783256443106169979900252867203272017312481364145777296469236551067677880078329827922057468456511231039716617825724199586309384155007065954270919829894391840810074402126518624176132069473636045246268161008371047509825142635077921937895489853046683837059534261163510046319246454328982917998416036992985834361798617293608268427988275507383021108856906471840017551460142266469848368137839427798403348217561074151136150916690227332385139325573273568825334046068844188397845215804137435415036719367082582578647326126403341100903968495783932597310505610156624467958218150331709193046479419766704)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [12316322969391562210468020238024357600766983501003474207689647022812416179148868585106801875329338,434248055396668113592465793076060515677893042689182637923534554672663148929339,27720756765291447749149410289213425208566182806428718307854536492488892732,55467842586218279971242467449372656454716564247216480080617309039819550065799312152384526874066843017360833618340,100895317765255677628154021789895537488520996209825178644050653390090023784560499539767965198334403008,6770970158145327195175630819351136197978025474188988146629091519175944476375099658364007854621119468550595025,826534443132974511131052033147848738466497144143506450458128486989098578142121363186440524195008469901817,23851442041111606604899868372949626544829504733463419033291263789688890248373225793070086293758326901379034705632884970258990412454797823]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 6720819055308016141655388405899717729965496469899435838821549610703683240465715025104813084137431016747645496031283454173629166627659476347480605783442953494131874119165491912938784123115865479404085715297501943573786246335214639350385493553230589981226586539712387949791159926544996209002367446757441858814070555227174697305159933054109594301027095378157181622279606668724344858187517425546667359470898623508048467935518793338006839303717468875360684877104202012754994450535954707904998610726871477447569418389897827844622104514987374706998981974743868252574388622093049375696650063874224953098603640453760123280902125940791359257392120420284642297730798149240395021833805092548018766072848803978677623868148901608439417036367290502544671103149851680245414711798714809398023833887979490930548713955929758950656054953644502988862803927205767965967518866564472022794724233770348306012345140109966350698275362971631199622503951197327004898490755603387520438510779153274662781527098182273629744723301397606436244674983090147880572008612865141530681363102219666414926005302400784377650138614587158646655759653999991178601580330268603903565135151254963824659924614617590082691655819833906374601035972039699634394430512748577705942357020863095590768607562159196138286055093676789276704836766253262022877625541775373596428417277964869125523548472460057088640987886250597224297741521868694180607002489290831965470029647352892244006259423680925170474876941391334528567016610996965670449037560370895762451647905749945442438092459681004457103967648188648401627568185998182961933217345951651939828613306096228980557872564805279243822322778539327662319468845409704441130636102231511413949245743708882977957154258585992909521957787323256345955725960951210508959253486339252052089000139036175312028257901596141776908247684955228266270506923897385207544028577229461669332481809828490051433374890654198992140302042563068843576068408166081593603317114266319067624911965053076999778379186936190397385927997679581070057051355011016347232041068900541552933135605226302704631943151000851805427648985166908128066013303152024292748750092115436604013294126339585606748418382772618918070174648964988731992053259235968134648539983501219803389775175892202764667003927874025624547409080407863943811176509842658782678501979598235901563982044739022513470779511643009012881440376407448375154761764802357581351176284860154403349225290900949441496532029752925205464040136665125702108534078752222429788721604080117653681878584419150484110526545802447193316476776356678130119725377475151409294605416586676815960483699805475431072334913298219589741237740196220647256135460216254298272880302001596856675253036868941971490758329539112592117178666933583866104532689342594190465898722674236046228679315682022202674783600992)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [12316335193100664817942850304127201711494113799897682799548383822911723482057190643436997245510323,7339757814910864930072024302183428557771234630417081243814503957717871523599728517500217697895285355968570045,895966530140486441659243369888701321590261653331038476883467176186510587915617768761253549070279940088529,68633269364757434141544973068304290350602979500335753256521133525484600008677457977001378327394624210,60127296019749805507154113069904393979912742919562906983449680762405231629270443493166915784870230128729478243028,7339757814910864930072024362906664587933874415445332805785099755738718647080520303453395136082208607860531925,68633269364757435355890906357802067644905395941780224024209565074329564104827373611472220963521798870,562243742636092900487536419375548746565626163820289606461842963785370309098881692088662780454354181792471,3464766218193341853857658229589188082019488076495022074734338622399192,3383881437058173007910007553843127215294188518174823001611388897764057,3383881437058172870220111290047628471493546972718594730161245072433882,4605900739674873040793898347524495331865609534015812456135417559329753574797306139260910800767446251397554907,4605900739674873040793898347524495331755127656117779004054868344118961171157873531514805466020115754290094812,4605900739674873040793898347524495331865609534015812456135417559329742683102297351559493931588839898945266397,4605900739674873040793898347524495331865609534017419516806266255849926947759121680304149694818702169464742623,9835084309108062734687687535474724350882222813160250138288732478810598887302434475757769053308042895681495776,9761692353396380446316141266825057568776732733506865142329129635950217355267602961899528459608518873711747809,1193852580850134401661258280516049104529187653005372363456653528692092837334362532879468598629271934706403,1158016664975289534292339204026953996079241325049617970898253703076672167395479957753374558736926220853988,79967783759023148616221829257830871603418994579862997061285505197905546778691694353131540260117180520254039761637,562243742636092900487536419375548746565626163820289606461842963785368315256907822964998268382736612958950,4605900739674873040793898347524495331755127656117779077650579112053300945665115648856198506869106609255195367,1193852580850134401661258280516049104529187653005372363456653528692092837334362532879468724738858936279784,68633269364757434141544973068304290350603381283910622381679944620108716342669088048887063778611536617,562243742636092900487536419375548746565626163820289606461842963785370309423499282159748615214076598002410,8378084639252616472356564095251988568188889316880697669870036040298502533909106473564436997186283,562243742636092900487536419375548746552139608066750490675593267479637747432778669179714699377033204572908,562243742636092900487536419375548746552139608066750490675593267479639741274752538303379211448650773406445,4605900739674873040793898347524495331865609537308830365959743087728750803397151369835495796879394961386218222,309096766336340459111904176233846093887389743177046799165575318234515177069477226494757026054278055987986637613277935,8378084639252616472356564095251988568188840247090009150309812236847735956480889502213319088513776,68633269364757434141544973068304290350602979304161354959337981844921429212660733952036896868965393137,562243742636092900487536419375548746565626163820289606461842963785368979059579614668639336731851444298483,562243742636092900487536419375548746552139606459689819826896747257258142199926439083289114684525761372916,8378084639252616472356564095251988568188840247090009150309812236685407353799959879971772261573365,68633269364757434141544973068304290352249287575718946101299189915205768553416766647911985230217585398,8378084639252616472356564095251988568188840247090009150309812237253403955594551476776662500221687,562243742636092900487536419375548746552139606459689819827262657846362013321586345373158262849577364333304,562243742636092900487536419375548746565626163820485780860139923809805535452798553141323740781520971997945,4605900739674873040793898347524495331755127657764288118386977878375385393316156067039989012163845771633992442,434248607576853624045641339105504022171002911339456954815244197668446138573563,1193852580850134401661258280516049104529187653005372363456653528692092837334362532880501760421385180652284,562243742636092900487536419375548746552139606459689819830551393521970081355920740226457802907045744190205,68633269364757434141544973068304290350603381283886675311575335242124602581129310687671740015208145662,68633269364757434141544973068304290350603381283910622381679944620108716501126622593693293540165133055,80118090484320673942806756016025389173171038236016725208571155508687576654026844944550216624743049218025773441794,309096766336340459111904176233846093887389743177046799162963872180301174837916361067144208843366785169640659796206339,20743132854905250128238338143909262676544990139863740565522193160833040140547380025582853973500563628876001726444577805673220,309096766336340459111904176233846093887389743177046807395509002305506219948080351693675600680576924969046599048209157,3557360069809505186549279032283066497177712830318101846032121349378933348034192134,3557360069809505176674845127108662693593164263316860779186580879920564077682008839,80118090484320673942806756016025389173171038236016725208693797056131882528214478245322141195739537262007854146312,68633269364757434141544973068304290350602979304161356787196326637481399186711452847288866229461295881,45617703874145332617628231972687731486537301027879073624689785732218916914095086407059666637898323917294442213432608088498954,68633269364757435355883492948778157265508235961722119895507296313902140576137637962142639020652471052,1077385033270169028747139169875351024427004062534792915810468725208716993887270767093283167751549615186710,33055330560223910659427540333310426365486757121009217786669081592572078826764137235167926611665651612984736247671844319109912,493794121687427734189956815037378698199099754127282764203445994683392721304797679546504757790893023929965597492880311,562243742636092900487536419375548746552139606459689834800712307814247622137540221726613867781811463103416,1200389766224570503914327116355751613852299509790843873,13384328711061119859140363365946056623037417766362646851700290861513000751947614874733928299733987,109644487550607566414517913444308866643718135093137573064485788177995655625554161426263060781153231852,493794121687427734188821904870187581257005857928888336686826293409521279004795485025018561491444443749587042785403898,562243742636092900487536419375550182169306216258479526981359800105195204849240240714212310134799135253500,4115954537322697992498311404242101430501356014963997439062870567874632197479114714753120259171245049546907776718660019199]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 10582759101764272107507327651182136261589771528323305965564812181795205104368001289555252883255036823377224892157361026628509902673998853257619164719621117305561005008588008370088522467086094179900365037678181434798314041485269868614453022064283561645172861328618484978127819529521209387252587249429398134611023051101196327255987876348567338319178299929845396906891172820246957548667058938650658672652164198143207122488110495848900268597681540902795389536372295979757416976982239944934532723856963589892741938999899155090254820235671619004676465785049018148776110428966554423286353859221231594806056730657461221183894419134961888029782027150070592062024434240051038173426509143374767010639801442839175475486194909409523171543939883208508358959310879706533365881406163865992126339696687634298168024697097328308629308396495825361133065162828314149967599946503591146303217838092211798284209961579604915648854052995557988203075182352047591877446478661868800121265999924291205365354368876286783668655748115263974525017868414967742169556423973696183150780995126024118313316944863909562215377171611208148465532370245163933857657501227206499424814348433250753883579533005598761568116411087123546393492599551198981366679583191574412972485090678719043796032795312546228391483743520526549527252239768942664736212220953490678690020066601999263582436898841425969340398564250317839125029922716524553867337431794076138765327600594802862136993900590901473899764817340111092684273968780199842787542628568171951872226438001478712538746126428501038561882237820196520877912731788757724776999501132597389234694687806137886988660109909240568058072531883981154420000758184548875900535978007061661545462555809149514200421165060318064364016298575229943667305112667901591416251358490321019219291644900552361665000596769790294713323828964398831652225591039061461527182046169854165770191043615186668655084216456956665768314364058594472971420227388028308208812940432112742816431130235579305391543101041532809695353898492362124025386328769296495020207515372451694364389800467638772130103684830422694415994111470552100947745338999824748898930395090059150238682097531901480843441441795595102366053092231242777729113880080741063536416568948605923694991745250137345133874467911104706783934025303362405980287349455017547946087343356256514735977129620764272815131017693946835795767327350947313931346839141951618505574387306253348945465646015845924277842069596994564417645995949740787155562478717372281881613593742027204484203973800300848470950896537698236216392960867378296915800334753490903917170609551093277244070118809038445178912515812349025888278711296259205522864208986023998788467770632567012690538429286409563182149311348711471526936680311467338540947300237309813479068020064226124491009793459121555831863894613155578835699397499900454675682866850171479216817543987016001673799997917043657280581639058026279503868824854985103893371510688077287196434505251821399460984995802483604664332986400471251357103986571091879729431749037673735231972391977358717832726228019129164927159120489684897921343949545)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [8378084639252616472356564095251988568188840271037079254919192215046989022761567791883877838070924,8378084639252616472356564095251988568188840271037079254919190220231251516316990510375676198102157,562243742636092900487536419375548746552139606459689834800712307765242309002939835780709285356861795706076,309096766336340459111904176233846093887389743287542155393647671439546891895802768182973010213796322995930203047437541,100895317765255677628154021789895537465483128840196513639288979038212922867479921730134740883608806741,362043663468233694322763864535332372499927842553160213045698032772120494852905791476623099170899051052277813800445271,29856945022911246220068989556794713,29856964829951874786151188919526746,26936109636613862862281541545403754,3712293296516267438089495713930563415442846881248504170226042127605505236938447831167735841577234753346045834783891760497,69453588596499881215543866928235172012083813979705984226692619866170293269723248189339154472564270555,38182514126311107825612190479754987224111426471577235675442082485109835974057708878772021916733443206335223145948,4660951431434461404511082880415403679617035563322337513758036271265110759638101414292789977663792993605363165,568963797782527026917856774681866637189941172849059927113445892066548228484812127226544939795963189503454,4660951431434461404511082880415403679617035566614150097422577850712820105798973005559522810427844116720231903,38182514126311107825754790956362986943422755402146330415952362956731753714682088934718944221445607263691201422816,38182514126311107825612190479754987224111426471577235675442082485109835974057708878772015870776107502288223970785,568963797782527026917796081112132691762798670441648369266210089622797576762279053072555717787273146770914,4660951431434461404510587074903899092434323163925591690111612310577364756247000444304797473071663226116220387,69453588596499881215299302275079730359923681083414040905048900611313596679829688681758869169583007204,5538028350021788427005853961809163391522104114394197300387249561260763729872045614335914666115375927372862137989681227237,568963797782527026915731884237453150933248559276905143219556703496446815390207731805941967336102321825254,38182514126311107825612190479754987224111426471577235675442082485109835974057708878772015871809197232409117042151,4660951431434461404493675595673216212445172197596406933254607418381446428734658091177295711890139942580495848,4660951431434461404493675595673216213880789364206205526787363584563532783779905169582653157055289141844092393,38182514126311107825754806373504828796114365182563566111560753924408270498599542197442112343962951367599077828074,4660951431434461404510585557193827041083486508096780453259595991334792727809170047627613466049581805964731883,4660951431434461404510585496470591010920846723068528891289000193313945604328378261674436027862658554072770028,568963797782527026917856796925708456984501410734779644788068767445796974723314270735645435052625301186029,568963797782527026917796081112132691762798670441648369266210089622797576762279053072555717787273146770926,20991059129801873728555085961712354888618371656911085534724241078814173136701455173858223521140847664516196628215168030057967,568963797782527026917735357876102529123013641989121054443956807684926370531281627339427639483935840380411,369128808693340065988916412387943923221688889056136581600957388196351515600383]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 869520071018966732986243340419933942269245390281657667443347003819215741812694216722756565265312753861982756097631739202906776338410380617552436104398693403522845010842465735006438138062541860182951773146281969335838437369185285573922030631363099088777178053751581298870272806846908335291224384019722045500906340190512993184563862365115949336484396039652139879891784487018350588387244039596382116904939824157532517560119494242614348747706357373394627586901510963846964758644818000668433736416037544734900003156924487329822225505668006100094598908605283695411004690381563781853306393920556608608977037978189948934554169976735145216880783403243663858681502732608601276419745018666623017793702674897552942312547686184301896920739083341221254298566004753806761072838194465832911663876638784922675532620670280356294466621357796095034406050713260209887674916094863524827201929913441592805159415807767178747716469859453064234304792187232605331401753336355117078514463554933820141897056680658253957328450329042767446682116712938390998416786056988069091781535211819017867993727648730450283275306126264135096965564135315809790312784065895863203577833112198318434015381042219635298535592133569150194881845274707030994121513704808219445117209280624784815204340897675806193320918836718951113987846738936990349798803229807225179216450385561634786255592296419631905721174575813243544181439887543897799353314229674795907449077076492738611287029437166479407291348957478208813033416419036084399359935295650199339504719511461968957938319799262886561573307432959389055727645959468921637127546894199034940805831591417440189076593086599771665042165242615355236500141441723551961616432702232040593964462300267057554214182125153573052276204888233221433353899304273463123056414157892279344198322900502076319293600934459137584918005576045059838203787152834340844578534473782477283711264627100936566834227275001488260819027094545303990352409666145038714837202438486165327325743897066371782907923687178589991518611821931315720762706348994323317769032465720262941185215136752781566527698051359280183511704269502007149764882194889746807807328643556087928979499240421490561722452213808339193237213566842976726753882154103763975974706092346284729434053547775989180602324412578387543921204673646348876292642656047532146965788969570566687856446602854298582126151041918694984965507031152073630257842015740480300182085340338039828580333883846663565203990995921730644395263397932447270189443358284246450184731726032602806892666727787336722270286938935006353621464438423380459287014980710454928994555305734801671629230698769549916944425985669972400802084287133074458951886705648785872371260352257088625494658198346709105755012415759271029814148121456850123899768383485685866910889360046781154993819859282899937856795779700612483474707334952005329757134588740795395229647897268732612313999488830889766385391003121544458485309796094610464998124290308151073967197)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [8478221264221176906164465609750943644840248812393863761691056633756676941291292351336148717643320,8378084639252616472356564095252009960551652554548971757014986873591379674644703195288191444821561,4660951431434461404493675595673216213880789364206205526787363584608134272847657250817432524632505337367340604,568963797782527026915853397386758854085560415677390925585713866020540212534990069847392038701701842183743,4660951431434461404493675595673216213880789364206205526787363584474171910638222196515126284806678916995589699,79967783759023148616221829257830871603418994552888239245960218004351972030549293957015776113892402874639945147972,568963797782527026915731884237453150933248559276905143219556569626641409757648692770665980455339348305477,4660951431434461404494671031392328532668910913710654561149725695355481145179108547636812196788643364306265670,8807608129509460718963336158831494914926424827040758710326551573944893894770686462873229767920607128321107555,568963797782527026915853397386758854085545603725869876651958250933468557320629395493524058356138104694470,69453588596499881215447527909989724937491402920178755887358699238263460595129725995319850679994001095,69453588596499881215299302275079730361570390942360132080717577751607798976125915883639878961361692438,568963797782527026917917483084748691223412341542885756344645202922604471716761783539350073121476553320217,4660951431434461404494671031392328532668789585722326029532841991646974421572705388390086943536544827192747803,8478221264221176906170799425261752668810912092364688421389743482790530388689046896766386794768158,312791155722740595307415064410152855339920805655160727818262555316531635313959340251594504558202928763177256548935462,69453588596499881215299302275079730359923681083414040905048900612645339704313814707522319711733917481,1503458885876545998284039343765527552672621313464072563807279305878532477151683850839234029356,69453588596499881215299302275079730338531318271130531935862387939813679593096434034013209798471952173,26936159182021465998391956910679854,379282492154423173526011401679331212174092975334779411347011438831037164557067424576499043358574055364482719268579120,379282492154423173526011401679331212174092975334779411347011438831040088497022392028409562648687487502535294862862129,379282492154423173526011401679331212174092975334779411347413295968691619128940336465964257599642707446146865748354867,25151990491887668129843731958572853,453160802797395927501159144766914479424175644683655294217046158154968900993462868686283589055325845209449944343226169,5394870988551284288209138282169884033500072994130256966437370073379881603314068786451564716859127919741609787,568963797782527026915853397386758854085552185744099161476126870810198786722649326436986592675591499130684,2532120709827301041044719011707667201125496776106367378774265631826407800942077490728038370309590068450379450170417981247,529502640778177125522825282803341146964361666712973769370400077322483432730379164021311872852688891347581444282230592,8478221264221176906204270576056914381550538080218762269753579337733140184637988265487658043680583,69453588596499881215566099009368736721605139608827652305000447703226096327343466245449969187806095180,69453588596499881215669886717040283670375816007366623731422811053255930466661010317206591219599255373,561516770812747641249900598081375483688010151539027185391850802847098524233311845022372744048950532483259823172986702,69453588596499881215669890335543072336506922993959905252919931467942951267928636550256091466884556623,69453588596499881215625422554773154251333164749123287574807155379144243310913842426850645792847406928,81320599337392636143849874832972801991987141690934324158552787774395621137789930544133540731335853222218183059285,8807608129509460718963336158794402546029874840301282452504264002071733952236506088125506706290167997379225431,4660951431434628286654865030468022734618379399535668618228366253238392302161390566293887775183253272157857624,4720988349533352544136243816820223418329972820068067524347368584456929331599106967951731380303893582309992048770399971162,561516770812747641249900598081373965711136842549734597522381744300441413252820478108760958621065239407341744615958365,8807608129509460718963336158779581158607498367287065366426148759196918877236198733129669626125794314060670814,2562385147680892789130258482085942308523864213413112036588145968678896919193014442664176314752780389993559262014791067489,8825951638127577703705356661897112414822372024427904061663620666588588110615826360540564280513000192809740130,1419778842146248531508992013619218559954070137632426056708850182406658685116630789121761714032451897233883486317454038156074901677925,312791155722740595307782272746913123587184473834415957196773903413780009595855732552271676502377713481470261906745190,4660951431434461404494671031392328532668910905482328207411917993214866009910736755539988376112725187138529129,2003747416280111461749543619195526102427498,308703554675883784786642347276030127855706325777596313765697921170999851559682576672694123561182743810126519280016046430103906286,123564946764793264473500665119273726477755117754297683446570851923677809219736486658612693862796751483075551805402779504517051168602053519346,2532120709827301041044719011707667201125496776106367473143956615444103568964498862333622526489422291021590728969858164723,69453588596499881215366010279166654335916021186401783724019247088885933102514891302487217468849891327]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 376366052145425185982391184894528044140882310675118171266942000828736022928609943491264101405537460441757236195854205649039109274777711911464076916491790319942442053568364104146918923397195495044634553067362024172291251848358691925401988850479363092744741063270321431219507238975738143053042203891964984047997158013548122325308764866146560752759564454214527971644999080466790761733507652573583548252671959142284907709698516285497092841944457263489057592084551826985772058711902086331956652203664107947743701288014211229664185839534552595116052130864153576131959293791350389209330283350193260600249930940337069399416140969762765329478378855939427175903820389459241688139694135669348411381529842561839450781111037963544761828831220756116739830125839423000824297933684934094210467881451659725055599231068950734145074077673824763771114144867677617210280154964402568925210216410670146175080518316213087697823734109320852020719078472377698756080072235281834618266805540580647822309524149858840289411008670248060073381205713846121110180957503222573901179327994825150673222629264342155288779905370684794617845433396636249019079370091899242397055778381102592345996857802427407860805577794642293905485737994151625750394037828698071688863882927495313800190866248706952392051183657444890342244267862821274859069894102604206132795762652775921314899020764784157905697247494247538952215980816351045599858464270699019724267260192409066226430529979887955535514931268269633049347303409046413078246349045157451759136172612193881114431689655492552429145105621752136530177502090253368705733968899179191372486653335242068185519995545629366429514676167277217935915046793562616357293334157820128380363829624309989343919600046849607661192798935964376265839353232427704332375514384543153641514599187246406949119205566489413653144476966251603531179835159738437163474569505733244594662771689548993031966401441328189686200291548090553691642547761451680725321568283273052641406244311485053082369850545525412778917703201646539659157808112391685961061146984621974165436167479702335514690665336082159376637275522209366838697108546319846414211665721479236500932804212842146081081695726503606309436107340345185200842769613159237589657968583704207117589180454972155239032578978013645468566356979610875892793659667171727220142423641976138556350295804477236511988891249032680634617403006194721736315381356377507457951579626423527502327401417026607246230009036364704255260623954051660194718212025385421366214367367122587814294580329962671107324500865824624890327456115693447122142750261604869164460348239825919800200618053189447361970866780470239487186700678289757227246188854547791651033372512281439436835039782687553459625227744342321510917859846156919417127302625226866945145167052979747127584172098375290379349074313787464990105591014169187712564881636778320241349327533606819803897936284356650406255641373858842984093424524809877809414885223123042375811719567973877616926365117201167553445925010349323439637261430571744196593159012632746790427165139539154292723569256275196842144090247237381953384336384484301893685750385192524477919168085597464409928786153070665931994170768766202880994128008736311396772966192024)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1034939119167624134054273520099619840620654954712579244378656106726180615255219892043085097459,1034939119167624134055377799515106330826644515650543568451048284161727877104045895918892984830,4697654129345448982805878139838493904624708752436205001648183549180151062890046025424891920874724107260897791]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2343827235847182049261630521085692745996297960647054394783592468645299241249760536237718614910535197341632698485899363858665174949600296677968729149451459512549623501671206587754488066875479953084028941738041963970545120304174669266899909417316370089335893460573066693674320704454986434839025683276493004321798338133552406503700530675744755832378537176514811020492424710591914507852889885713529901454799606926947180615213092073626582032438788428820382288140018700179116988123592463805225628637718806471444519917593196688664126820604621782542672374437370043148367566231363308151342932037605111958909199583900876475613700174851237556718482635638205052193555936442957258851424670392025589041500648071337270280597203104260355976356656938153118832070262889019403803891782349623861491520549043694923820893879174900939580802781373818829024473972149322263668086059704992233900833572427199603584845383623504176635673612371385889829529003103779461702901824101077974327910867531288501693340237809567784401436887250834513391911656178202449295204190110360074676929033543060017991770420065665307969045627567995408797242925683027309607729242220686410067922434841536424004178222189461279286776939454656290161510662642399495974931499454776222251520408718795217370289717172031298503072568398914233869018756264965515536257629339048435937419184483558520041684758078362043027559075550409689730942143464933266603327844617411169458586245753434417470214774100267201019347902737027070465201296333497473796281071009076650999805787873176743904772665540044302824722994885003751762428776158207954489384232663310252286713768845714101999399496582961732240349486254343021230736017488173296224293717750597238257618447520264173062291544915930956403333164244763372089682370880174902972365999920820113673403974619578744452001704190655513663808437462758755370332619851833054554173731245917314209461700796820910150555645534221261448843395478295958414657197408354019977993711373072337651013081427203923806757413617939762053056033857766562596940010193318726547484532683458259049757314718777947963605931346017908671170186914557947523225802792365219186326542612817362227663994137729395254723088506085703105827970835586620425644874838148816685311416931416083417791888129146916390025613887341148350022590197158876480725620382562833765380249788027948791519018101097864626796601749611842430253160862725905372618188768853824780151525099671869453342913430529634056204458606023751401693184243113994538171075393259323790612044442699295554661383618094792394352952185434482533695080529196464150516410735912871062390781177014129222940508737766181352125745473623533029463333756290413402525646095226315397855403658187686577878806805650296049648797556652647126026992639428461613839384047476037876083146088513390694798710625561544749250034268261624889624836128101154397247983728620136708502228325288765694652166835836257495952231198995778011845763354059056955794333912342868328360114632366370261984068198319408973891855737342)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [126335341695266617926425719406469816637638938611610837807654254999077926341361675886766597]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 6 s13 10752 (Replay.Compact.unpack 6 10752 142066298273390436347147215500)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33018838216177913022759073614693816656679217691755529643800802071433439346696 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))) 10757
  rw [show get s14 10757 = 33018838216177913022759073614693816656679217691755529643800802071433439346696 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33018838216177913022759073614693816656679217691755529643800802071433439346696)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = false)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b54 : f 54 = false)
    (b56 : f 56 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33018838216177913022759073614693816656679217691755529643800802071433439346696 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33018838216177913022759073614693816656679217691755529643800802071433439346696 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=46 ∨ z.val=77 ∨ z.val=99 ∨ z.val=108 ∨ z.val=113 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=248 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b23,b38,b49,b54,b56,b61,b63,b65,b76,b77,b80,b86,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have b23 : total t p u 23 = false := by
    have eq : total t p u 23 = true ↔ (∃ i, q i = (fun h : Fin 6 => (22 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 22 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 22 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b54 : total t p u 54 = false := by
    have eq : total t p u 54 = true ↔ (∃ i, q i = (fun h : Fin 6 => (53 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 53 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 53 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j7.mpr trivial)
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
  have b80 : total t p u 80 = false := by
    have eq : total t p u 80 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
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
  have b124 : total t p u 124 = false := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b23 b38 b49 b54 b56 b61 b63 b65 b76 b77 b80 b86 b112 b113 b124 b125 b127

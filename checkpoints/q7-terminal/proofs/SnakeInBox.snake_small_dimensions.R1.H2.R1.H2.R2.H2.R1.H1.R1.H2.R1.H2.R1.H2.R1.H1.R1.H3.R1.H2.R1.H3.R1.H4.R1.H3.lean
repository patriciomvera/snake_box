import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4309253) (leaf 4342021))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374789) (leaf 8246941245443)) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4276487) (leaf 13745036271623))) (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 40133852209157)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40133852274697) (leaf 18143619719177)) (.fork (leaf 48933166587913) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4309265))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46730922074117)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 31339638366229))) (.fork (.fork (leaf 47830836387863) (leaf 47830433718279)) (.fork (leaf 688339999733990172990103502854) (leaf 4325655)))) (.fork (.fork (.fork (leaf 31337759301641) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 4227353) (.fork (leaf 4276505) (leaf 4325657)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 698225385127853240133640929290)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 18144022454287)) (.fork (leaf 17044242358287) (leaf 18144022437905)))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 54428443107331)) (.fork (leaf 54429248413699) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 727958917284696616160911966214)) (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 32438747504683)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781)))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4292909)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747749031476021552104815771662) (leaf 4210991))) (.fork (.fork (leaf 4358447) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 62125695672337)))) (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 4374835)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 66528305684533)) (.fork (leaf 4227381) (.fork (leaf 66524279136281) (leaf 66524279119897)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 4260153)) (.fork (leaf 33539064504365) (leaf 33538661785629))) (.fork (.fork (leaf 69823216705583) (leaf 69823216607263)) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (leaf 46734412128261))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535388905541) (leaf 51132995575877)) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 48934106505287) (leaf 4211015))) (.fork (.fork (leaf 57729259986953) (leaf 57729259970569)) (.fork (leaf 57729796874249) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 66527500640329) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (leaf 50033081294923))) (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4292939)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391243) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (.fork (leaf 4292941) (leaf 4342093)) (.fork (leaf 4391245) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 52232104501263)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (leaf 4211023))) (.fork (.fork (leaf 4391247) (leaf 44535523156041)) (.fork (leaf 62127843434573) (leaf 44535523155985)))) (.fork (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62127843434513) (leaf 62127843418185))) (.fork (.fork (leaf 44535388905489) (leaf 62127843418129)) (.fork (leaf 62127843385361) (.fork (leaf 50033618231379) (leaf 836910939368709853920291733522)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062539150880236142612) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 4243797)) (.fork (leaf 4276565) (leaf 47834326425623)))) (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 48934106603593)) (.fork (leaf 66526426882121) (leaf 48934106505241))) (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769417)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 51133398212635)) (.fork (leaf 50033349713947) (leaf 51133398294605))) (.fork (.fork (leaf 51132995575837) (leaf 69825364418639)) (.fork (leaf 69825364353055) (leaf 4366867)))) (.fork (.fork (.fork (leaf 124802288099427) (leaf 124801751244899)) (.fork (leaf 124802288148579) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 881482221023039860632889884708)) (.fork (leaf 4227429) (leaf 4358501))) (.fork (.fork (leaf 4391269) (leaf 61029942616163)) (.fork (leaf 57731273482311) (leaf 61029808365639)))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 62129454243913)) (.fork (leaf 66527500755017) (leaf 62129454227529))) (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 891386950410734484999266664488) (.fork (leaf 70926621089897) (leaf 4276585)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 67627146567755) (leaf 58830516477995))) (.fork (.fork (leaf 62129722712109) (leaf 59930564993069)) (.fork (leaf 62129722662957) (leaf 62129722466349)))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 69826572574827)) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (.fork (leaf 62129856700463) (leaf 69826438324271)) (.fork (leaf 69826438094895) (leaf 70927023743087))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4334095) (leaf 4358513)))) (.fork (.fork (.fork (leaf 63228563054643) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 66528306044981))) (.fork (.fork (leaf 66528305913909) (leaf 64328208916533)) (.fork (leaf 921101138278638931019851006004) (.fork (leaf 921101138278652443468940214324) (leaf 4243829)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325749) (leaf 69827109511283)) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (.fork (leaf 69827109511223) (leaf 70927023808631)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 4227449) (leaf 4301323)) (.fork (leaf 4358521) (.fork (leaf 69827243696219) (leaf 69827243696187)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (leaf 137997233119339))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 137996964618299) (leaf 137996964552763)))) (.fork (.fork (.fork (leaf 4268551) (leaf 69827243729007)) (.fork (leaf 69827243663423) (leaf 69827243532351))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4235779)) (.fork (leaf 4292991) (.fork (leaf 70927023808625) (leaf 950815326183445870738781503552)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56, 48, 32, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292993) (leaf 80823031193603)) (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4538755))) (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 78624276406403)) (.fork (leaf 91818415939715) (leaf 91818818592899))) (.fork (.fork (leaf 109411004637315) (leaf 92918464454791)) (.fork (leaf 92918464454789) (leaf 110512261111941)))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)) (.fork (leaf 4456841) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 95117487743109) (.fork (leaf 980510172086854270676569718796) (leaf 4489613)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113809185431687) (leaf 113810124972175)) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823)) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (.fork (leaf 88520417992841) (leaf 88520417976457)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 117110136283269))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)) (.fork (leaf 134704470073493) (.fork (leaf 4522389) (leaf 86322065858587)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397525) (leaf 121506840682651)))) (.fork (.fork (.fork (leaf 105014166282395) (leaf 105014032031887)) (.fork (leaf 122606218076303) (leaf 123705863954577))) (.fork (.fork (leaf 123708011454623) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 123708011454609))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123708011454497) (leaf 141302345244833)) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (.fork (leaf 127004935774343) (leaf 101717107876007)) (.fork (leaf 105015642808487) (.fork (leaf 101716168335525) (leaf 101716168335497)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [96, 112, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128105521160359) (leaf 128104447385737)) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)))) (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)) (.fork (leaf 4473257) (leaf 4506025))) (.fork (.fork (leaf 4571561) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4407723) (leaf 4489643)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 130303739125805))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424109) (leaf 4440493)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571565) (leaf 131403384971431)) (.fork (leaf 105015105872015) (leaf 131404458746023))) (.fork (.fork (leaf 105015105871919) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))) (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 133602945179827) (leaf 101717107974323)))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 105015642841255) (leaf 135801968418983)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135802505322663) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 106115691389111) (leaf 136905775063223)) (.fork (leaf 106115288719541) (leaf 101717107974313)))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 136902151184567) (leaf 136901614297257))) (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 136901614280873) (.fork (leaf 136902151184553) (leaf 105015911211163)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 106115557187757) (leaf 139100906021037))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139100905971885)))) (.fork (.fork (.fork (leaf 139100905906333) (leaf 106115691405495)) (.fork (leaf 106115691405487) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 106115691307167)) (.fork (leaf 141300197744829) (.fork (leaf 106115691389089) (leaf 1109271653573446052925511303232)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (leaf 4596271))) (.fork (.fork (leaf 124807791796355) (leaf 1119166711812874212685653246020)) (.fork (leaf 4424133) (leaf 4440517))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 4506053)) (.fork (leaf 4587973) (leaf 122609976598727))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558)))) (.fork (.fork (.fork (leaf 123710025113807) (leaf 132507191877839)) (.fork (leaf 4407759) (leaf 123709085573321))) (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353741)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132506252353681) (leaf 120410953392339))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412)))) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621))) (.fork (.fork (leaf 136905641107669) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 121] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614550)) (.fork (leaf 136905775325399) (leaf 123709622509781))) (.fork (.fork (leaf 136903762043093) (leaf 136904298930391)) (.fork (leaf 136904298930389) (leaf 122610379350171)))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407790235) (leaf 123709890978005))) (.fork (.fork (leaf 139103322218715) (leaf 139103322218709)) (.fork (leaf 139103322218701) (.fork (leaf 123710025195735) (leaf 123710025195727)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025162959) (leaf 123710025162911)) (.fork (leaf 123710025179297) (leaf 123710025113761))) (.fork (.fork (leaf 123709890961569) (leaf 123709890896033)) (.fork (leaf 123709622460577) (leaf 1188499817268446144018875940960)))) (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 127008828317795)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 135805324288227)) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037671)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 132506789388457)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728683)) (.fork (leaf 132507057873069) (leaf 139104127639725)))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 139104127590573) (leaf 132507192090831))) (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 132507191861423) (leaf 131407411798191)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742)) (.fork (leaf 4456943) (leaf 4588015))) (.fork (.fork (leaf 141303419363561) (leaf 141303419347177)) (.fork (leaf 132507057856721) (leaf 1228113899115946189564484649072)))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (leaf 138005152948451))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 139104933028083) (leaf 139104664576213)))) (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641074869)) (.fork (leaf 139104664461525) (leaf 139104664461493))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092)) (.fork (leaf 141304224751861) (leaf 4522485))) (.fork (.fork (leaf 136905775538359) (leaf 136905775440055)) (.fork (leaf 136905775308983) (leaf 1247920940039696207939779362936)))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (leaf 139105067163771)))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4522493)) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751841)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686305)) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (.fork (leaf 141303956250849) (leaf 141303956250817)) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1318945)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (leaf 1450033))) (.fork (.fork (leaf 1515577) (leaf 1564735)) (.fork (leaf 1597507) (leaf 1613893)))) (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1679437))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 35 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1908841))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (leaf 2007157)))) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2105473) (leaf 96216998600721))) (.fork (.fork (leaf 137998441078801) (leaf 100617058443311)) (.fork (leaf 138000722780211) (.fork (leaf 138000991215671) (leaf 9663807499)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 26 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1204363) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 11677319179)) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1138755) (leaf 14228217940))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 8 1 (by decide))⟩,⟨(jointC h 4 1 8 1 (by decide)),(jointC h 4 0 11 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 105562780467216))) (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 113259361976336) (leaf 116557896908816)))) (.fork (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11678146606) (leaf 12080799796)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩,⟨(jointC h 8 1 16 1 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 1597587) (leaf 13825630286))) (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (leaf 16644202616)))) (.fork (.fork (.fork (leaf 16912638076) (leaf 10200834072)) (.fork (leaf 10939990040) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 105563317338136)) (.fork (leaf 10201096216) (leaf 13087473688))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩,⟨(jointC h 8 1 32 1 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 11 0 16 0 (by decide))⟩,⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩,⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 117657945423896) (leaf 131951596797976))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12885426211) (leaf 12886237248))) (.fork (.fork (leaf 1335363) (leaf 16643981347)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 41 0 (by decide))⟩,⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 59 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩,⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩,⟨(jointC h 16 0 61 0 (by decide)),⟨(jointC h 16 1 61 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (leaf 113261375242286))) (.fork (.fork (leaf 116559910174766) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 138550143057966)))) (.fork (.fork (.fork (leaf 105565196386356) (leaf 13087703092)) (.fork (leaf 113261777895476) (leaf 116560312827956))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 12885450816) (leaf 13087801408)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (leaf 131954281152576))) (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 13825065027) (leaf 14228676692)))) (.fork (.fork (.fork (leaf 14362001475) (leaf 16107044931)) (.fork (leaf 16643981379) (leaf 16912449603))) (.fork (.fork (leaf 16913031292) (leaf 131955220676686)) (.fork (leaf 136353267253326) (.fork (leaf 138552290541646) (leaf 138552693194836)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 61 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩,⟨(jointC h 38 0 59 0 (by decide)),⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138552827412566) (leaf 136355548954736)) (.fork (leaf 138554572243056) (leaf 138555109113976))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2301963) (leaf 2482187)))) (.fork (.fork (.fork (leaf 2531339) (leaf 2695179)) (.fork (leaf 2727947) (leaf 3022859))) (.fork (.fork (leaf 3022987) (leaf 3088395)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3481739)))))) :=
  ⟨⟨⟨⟨(jointC h 42 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩,⟨(jointC h 55 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩,⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩,⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 0 7 1 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3678219) (leaf 3678347))) (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 17516593168) (leaf 18858770448)))) (.fork (.fork (.fork (leaf 20335165456) (leaf 20737818640)) (.fork (leaf 22079995920) (leaf 22348431376))) (.fork (.fork (leaf 22885302288) (leaf 23019520016)) (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 28522446864)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 7 0 1 0 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩,⟨(endpointC h 7 0 35 0 (by decide)),(endpointC h 7 0 37 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 41 0 (by decide)),(endpointC h 7 0 42 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29327753232) (leaf 30133059600)) (.fork (leaf 31609454608) (leaf 32280543248))) (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 34159591440) (leaf 2236563)))) (.fork (.fork (.fork (leaf 2302099) (leaf 2482323)) (.fork (leaf 2531475) (leaf 2695315))) (.fork (.fork (leaf 2728083) (leaf 3022995)) (.fork (leaf 3088531) (.fork (leaf 3285139) (leaf 3481747)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 42 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩,⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩,⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 37 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩,⟨(endpointC h 8 1 59 0 (by decide)),⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3514515) (leaf 3530899)) (.fork (leaf 3580051) (leaf 3596435))) (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3858579) (leaf 3940499)))) (.fork (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 4169875) (leaf 18321965080))) (.fork (.fork (leaf 19127271448) (leaf 20335231000)) (.fork (leaf 22080061464) (.fork (leaf 22348496920) (leaf 22885367832)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 21 1 (by decide)),(endpointC h 8 1 22 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 31 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩,⟨(endpointC h 8 1 61 1 (by decide)),(endpointC h 11 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 13 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩,⟨(endpointC h 11 0 35 0 (by decide)),⟨(endpointC h 11 0 37 0 (by decide)),(endpointC h 11 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23959109656) (leaf 24764416024)) (.fork (leaf 25301286936) (leaf 26911899672))) (.fork (.fork (leaf 28522512408) (leaf 28925165592)) (.fork (leaf 30133125144) (leaf 31072649240)))) (.fork (.fork (.fork (leaf 32280608792) (leaf 33354350616)) (.fork (leaf 33891221528) (leaf 34159656984))) (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2301987) (.fork (leaf 2482211) (leaf 2531363)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 49 0 (by decide)),(endpointC h 11 0 55 0 (by decide))⟩,⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 19 1 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩,⟨(endpointC h 11 0 31 1 (by decide)),(endpointC h 11 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩,⟨(endpointC h 11 0 59 1 (by decide)),(endpointC h 11 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩,⟨(endpointC h 16 0 11 0 (by decide)),⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695203) (leaf 2727971)) (.fork (leaf 3022883) (leaf 3023011))) (.fork (.fork (leaf 3088419) (leaf 3285027)) (.fork (leaf 3285155) (leaf 3481763)))) (.fork (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678243) (leaf 3678371))) (.fork (.fork (leaf 4137123) (leaf 18322145326)) (.fork (leaf 18859016238) (.fork (leaf 22080241710) (leaf 22348677166)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 11 0 (by decide)),⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764596270) (leaf 25301467182)) (.fork (leaf 26912079918) (leaf 28522692654))) (.fork (.fork (leaf 30133305390) (leaf 33354530862)) (.fork (leaf 33891401774) (leaf 34159837230)))) (.fork (.fork (.fork (leaf 18322194484) (leaf 22080290868)) (.fork (leaf 24764645428) (leaf 25301516340))) (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 34159886388)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩,⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩,⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 17516986432) (leaf 18322292800)) (.fork (leaf 18859163712) (leaf 20335558720))) (.fork (.fork (leaf 22080389184) (leaf 22348824640)) (.fork (leaf 22483042368) (leaf 22885695552)))) (.fork (.fork (.fork (leaf 24764743744) (leaf 25301614656)) (.fork (leaf 26912227392) (leaf 28522840128))) (.fork (.fork (leaf 28925493312) (leaf 29328146496)) (.fork (leaf 30133452864) (.fork (leaf 31475630144) (leaf 32280936512)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 1 0 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩,⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩,⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩,⟨(endpointC h 31 0 31 1 (by decide)),⟨(endpointC h 31 0 41 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354678336) (leaf 33891549248)) (.fork (leaf 34159984704) (leaf 2236483))) (.fork (.fork (leaf 2236611) (leaf 2302019)) (.fork (leaf 2482243) (leaf 2531395)))) (.fork (.fork (.fork (leaf 2695235) (leaf 2728003)) (.fork (leaf 2744387) (leaf 3022915))) (.fork (.fork (leaf 3023043) (leaf 3088451)) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3481667)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 61 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩,⟨(endpointC h 32 0 38 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 0 7 1 (by decide)),⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3580099) (leaf 3678275))) (.fork (.fork (leaf 3678403) (leaf 3940419)) (.fork (leaf 4071491) (leaf 4137155)))) (.fork (.fork (.fork (leaf 18322407502) (leaf 24764858446)) (.fork (leaf 26912342094) (leaf 28522954830))) (.fork (.fork (leaf 30133567566) (leaf 18322456660)) (.fork (leaf 26912391252) (.fork (leaf 28523003988) (leaf 30133616724)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322473046) (leaf 24764923990)) (.fork (leaf 26912407638) (leaf 30133633110))) (.fork (.fork (leaf 18322686064) (leaf 22080782448)) (.fork (leaf 26912620656) (leaf 30133846128)))) (.fork (.fork (.fork (leaf 33355071600) (leaf 18322751608)) (.fork (leaf 24765202552) (leaf 26912686200))) (.fork (.fork (leaf 30133911672) (leaf 33355137144)) (.fork (leaf 17517478012) (.fork (leaf 18322784380) (leaf 18859655292)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩,⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 35 0 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩,⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩,⟨(endpointC h 61 0 1 0 (by decide)),⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20336050300) (leaf 22080880764)) (.fork (leaf 22349316220) (leaf 24765235324))) (.fork (.fork (leaf 25302106236) (leaf 26912718972)) (.fork (leaf 28523331708) (leaf 28791767164)))) (.fork (.fork (.fork (leaf 28925984892) (leaf 29328638076)) (.fork (leaf 29462855804) (leaf 30133944444))) (.fork (.fork (leaf 31073468540) (leaf 31476121724)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩,⟨(endpointC h 61 0 37 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩,⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩,⟨(endpointC h 61 0 26 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 41 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4342019)))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4309253) (leaf 4342021))))) (.fork (.fork (.fork (.fork (leaf 4374789) (leaf 8246941245443)) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4276487) (leaf 13745036271623))) (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 40133852209157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852274697) (leaf 18143619719177)) (.fork (leaf 48933166587913) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)))))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4309265))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46730922074117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 31339638366229))) (.fork (.fork (leaf 47830836387863) (leaf 47830433718279)) (.fork (leaf 688339999733990172990103502854) (leaf 4325655)))) (.fork (.fork (.fork (leaf 31337759301641) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 4227353) (.fork (leaf 4276505) (leaf 4325657)))))) (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 698225385127853240133640929290)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 18144022454287)) (.fork (leaf 17044242358287) (leaf 18144022437905)))) (.fork (.fork (.fork (leaf 18143888220177) (leaf 54428443107331)) (.fork (leaf 54429248413699) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 727958917284696616160911966214)) (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 32438747504683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (leaf 95111849844781)))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4292909)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)))))) (.fork (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747749031476021552104815771662) (leaf 4210991))) (.fork (.fork (leaf 4358447) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 62125695672337)))) (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 4374835)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 66528305684533)) (.fork (leaf 4227381) (.fork (leaf 66524279136281) (leaf 66524279119897))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 4260153)) (.fork (leaf 33539064504365) (leaf 33538661785629))) (.fork (.fork (leaf 69823216705583) (leaf 69823216607263)) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (leaf 46734412128261))))) (.fork (.fork (.fork (.fork (leaf 44535388905541) (leaf 51132995575877)) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 48934106505287) (leaf 4211015))) (.fork (.fork (leaf 57729259986953) (leaf 57729259970569)) (.fork (leaf 57729796874249) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080))))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 66527500640329) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4391241) (leaf 50033081294923))) (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4292939)))))) (.fork (.fork (.fork (.fork (leaf 4391243) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (.fork (leaf 4292941) (leaf 4342093)) (.fork (leaf 4391245) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 52232104501263)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (leaf 4211023))) (.fork (.fork (leaf 4391247) (leaf 44535523156041)) (.fork (leaf 62127843434573) (leaf 44535523155985)))) (.fork (.fork (.fork (leaf 62127843434569) (leaf 44535523123217)) (.fork (leaf 62127843434513) (leaf 62127843418185))) (.fork (.fork (leaf 44535388905489) (leaf 62127843418129)) (.fork (leaf 62127843385361) (.fork (leaf 50033618231379) (leaf 836910939368709853920291733522)))))) (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062539150880236142612) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 841863304062557166928214507588) (leaf 4243797)) (.fork (leaf 4276565) (leaf 47834326425623)))) (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 48934106603593)) (.fork (leaf 66526426882121) (leaf 48934106505241))) (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769417))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 51133398212635)) (.fork (leaf 50033349713947) (leaf 51133398294605))) (.fork (.fork (leaf 51132995575837) (leaf 69825364418639)) (.fork (leaf 69825364353055) (leaf 4366867)))) (.fork (.fork (.fork (leaf 124802288099427) (leaf 124801751244899)) (.fork (leaf 124802288148579) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))))) (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 881482221023039860632889884708)) (.fork (leaf 4227429) (leaf 4358501))) (.fork (.fork (leaf 4391269) (leaf 61029942616163)) (.fork (leaf 57731273482311) (leaf 61029808365639)))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 62129454243913)) (.fork (leaf 66527500755017) (leaf 62129454227529))) (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 891386950410734484999266664488) (.fork (leaf 70926621089897) (leaf 4276585)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 61030076801099)) (.fork (leaf 67627146567755) (leaf 58830516477995))) (.fork (.fork (leaf 62129722712109) (leaf 59930564993069)) (.fork (leaf 62129722662957) (leaf 62129722466349)))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 69826572574827)) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (.fork (leaf 62129856700463) (leaf 69826438324271)) (.fork (leaf 69826438094895) (leaf 70927023743087))))) (.fork (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4334095) (leaf 4358513)))) (.fork (.fork (.fork (leaf 63228563054643) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 66528306044981))) (.fork (.fork (leaf 66528305913909) (leaf 64328208916533)) (.fork (leaf 921101138278638931019851006004) (.fork (leaf 921101138278652443468940214324) (leaf 4243829))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325749) (leaf 69827109511283)) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (.fork (leaf 69827109511223) (leaf 70927023808631)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 4227449) (leaf 4301323)) (.fork (leaf 4358521) (.fork (leaf 69827243696219) (leaf 69827243696187)))))) (.fork (.fork (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (leaf 137997233119339))) (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 137996964618299) (leaf 137996964552763)))) (.fork (.fork (.fork (leaf 4268551) (leaf 69827243729007)) (.fork (leaf 69827243663423) (leaf 69827243532351))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 4235779)) (.fork (leaf 4292991) (.fork (leaf 70927023808625) (leaf 950815326183445870738781503552)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292993) (leaf 80823031193603)) (.fork (leaf 80823165411331) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4538755))) (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)))))) (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 78624276406403)) (.fork (leaf 91818415939715) (leaf 91818818592899))) (.fork (.fork (leaf 109411004637315) (leaf 92918464454791)) (.fork (leaf 92918464454789) (leaf 110512261111941)))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)) (.fork (leaf 4456841) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 95117487743109) (.fork (leaf 980510172086854270676569718796) (leaf 4489613))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113809185431687) (leaf 113810124972175)) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823)) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (.fork (leaf 88520417992841) (leaf 88520417976457)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))) (.fork (.fork (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 117110136283269))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)) (.fork (leaf 134704470073493) (.fork (leaf 4522389) (leaf 86322065858587))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397525) (leaf 121506840682651)))) (.fork (.fork (.fork (leaf 105014166282395) (leaf 105014032031887)) (.fork (leaf 122606218076303) (leaf 123705863954577))) (.fork (.fork (leaf 123708011454623) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 123708011454609))))) (.fork (.fork (.fork (.fork (leaf 123708011454497) (leaf 141302345244833)) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (.fork (leaf 127004935774343) (leaf 101717107876007)) (.fork (leaf 105015642808487) (.fork (leaf 101716168335525) (leaf 101716168335497))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128105521160359) (leaf 128104447385737)) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)))) (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)) (.fork (leaf 4473257) (leaf 4506025))) (.fork (.fork (leaf 4571561) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 4407723) (leaf 4489643)))))) (.fork (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 130303739125805))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (leaf 103915459813421))) (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424109) (leaf 4440493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571565) (leaf 131403384971431)) (.fork (leaf 105015105872015) (leaf 131404458746023))) (.fork (.fork (leaf 105015105871919) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))) (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))))) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 133602945179827) (leaf 101717107974323)))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 105015642841255) (leaf 135801968418983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135802505322663) (leaf 1084509830362490931463398277174)) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 106115691389111) (leaf 136905775063223)) (.fork (leaf 106115288719541) (leaf 101717107974313)))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 136902151184567) (leaf 136901614297257))) (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 136901614280873) (.fork (leaf 136902151184553) (leaf 105015911211163)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 106115557187757) (leaf 139100906021037))) (.fork (.fork (leaf 106115557138605) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139100905971885)))) (.fork (.fork (.fork (leaf 139100905906333) (leaf 106115691405495)) (.fork (leaf 106115691405487) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 106115691307167)) (.fork (leaf 141300197744829) (.fork (leaf 106115691389089) (leaf 1109271653573446052925511303232))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (leaf 4596271))) (.fork (.fork (leaf 124807791796355) (leaf 1119166711812874212685653246020)) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 4506053)) (.fork (leaf 4587973) (leaf 122609976598727))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535060736335292688089166) (leaf 1143928535577249675705230868558)))) (.fork (.fork (.fork (leaf 123710025113807) (leaf 132507191877839)) (.fork (leaf 4407759) (leaf 123709085573321))) (.fork (.fork (leaf 114912858284177) (leaf 132506252353743)) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132506252353681) (leaf 120410953392339))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363639204299945443412)))) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621))) (.fork (.fork (leaf 136905641107669) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)))))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163737994057491022557568614550)) (.fork (leaf 136905775325399) (leaf 123709622509781))) (.fork (.fork (leaf 136903762043093) (leaf 136904298930391)) (.fork (leaf 136904298930389) (leaf 122610379350171)))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407790235) (leaf 123709890978005))) (.fork (.fork (leaf 139103322218715) (leaf 139103322218709)) (.fork (leaf 139103322218701) (.fork (leaf 123710025195735) (leaf 123710025195727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025162959) (leaf 123710025162911)) (.fork (leaf 123710025179297) (leaf 123710025113761))) (.fork (.fork (leaf 123709890961569) (leaf 123709890896033)) (.fork (leaf 123709622460577) (leaf 1188499817268446144018875940960)))) (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 127008828317795)))))) (.fork (.fork (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4588003)))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 135805324288227)) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037671)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 132506789388457))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728683)) (.fork (leaf 132507057873069) (leaf 139104127639725)))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 139104127590573) (leaf 132507192090831))) (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 132507191861423) (leaf 131407411798191)))))) (.fork (.fork (.fork (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742)) (.fork (leaf 4456943) (leaf 4588015))) (.fork (.fork (leaf 141303419363561) (leaf 141303419347177)) (.fork (leaf 132507057856721) (leaf 1228113899115946189564484649072)))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (leaf 138005152948451))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 139104933028083) (leaf 139104664576213)))) (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (.fork (leaf 139104933028021) (leaf 136905641074869)) (.fork (leaf 139104664461525) (leaf 139104664461493))))) (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092)) (.fork (leaf 141304224751861) (leaf 4522485))) (.fork (.fork (leaf 136905775538359) (leaf 136905775440055)) (.fork (leaf 136905775308983) (leaf 1247920940039696207939779362936)))) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163867) (leaf 139105067163771)))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573))) (.fork (.fork (leaf 4465183) (leaf 4522493)) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751841)))))) (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686305)) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (.fork (leaf 141303956250849) (leaf 141303956250817)) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (leaf 1155085))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1318945)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (leaf 1450033))) (.fork (.fork (leaf 1515577) (leaf 1564735)) (.fork (leaf 1597507) (leaf 1613893)))) (.fork (.fork (.fork (leaf 1630279) (leaf 1646665)) (.fork (leaf 1663051) (leaf 1679437))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (leaf 1908841))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (leaf 2007157)))) (.fork (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2105473) (leaf 96216998600721))) (.fork (.fork (leaf 137998441078801) (leaf 100617058443311)) (.fork (leaf 138000722780211) (.fork (leaf 138000991215671) (leaf 9663807499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1204363) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 11677319179)) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 1138755) (leaf 14228217940))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))))) (.fork (.fork (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 105562780467216))) (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 113259361976336) (leaf 116557896908816)))) (.fork (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 10201751576) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11678146606) (leaf 12080799796)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 1597587) (leaf 13825630286))) (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (leaf 16644202616)))) (.fork (.fork (.fork (leaf 16912638076) (leaf 10200834072)) (.fork (leaf 10939990040) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 105563317338136)) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 117657945423896) (leaf 131951596797976))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12885426211) (leaf 12886237248))) (.fork (.fork (leaf 1335363) (leaf 16643981347)) (.fork (leaf 16912449571) (.fork (leaf 16912769148) (leaf 98967723868206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (leaf 113261375242286))) (.fork (.fork (leaf 116559910174766) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 138550143057966)))) (.fork (.fork (.fork (leaf 105565196386356) (leaf 13087703092)) (.fork (leaf 113261777895476) (leaf 116560312827956))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 12885450816) (leaf 13087801408)))))) (.fork (.fork (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (leaf 131954281152576))) (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 13825065027) (leaf 14228676692)))) (.fork (.fork (.fork (leaf 14362001475) (leaf 16107044931)) (.fork (leaf 16643981379) (leaf 16912449603))) (.fork (.fork (leaf 16913031292) (leaf 131955220676686)) (.fork (leaf 136353267253326) (.fork (leaf 138552290541646) (leaf 138552693194836)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138552827412566) (leaf 136355548954736)) (.fork (leaf 138554572243056) (leaf 138555109113976))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2301963) (leaf 2482187)))) (.fork (.fork (.fork (leaf 2531339) (leaf 2695179)) (.fork (leaf 2727947) (leaf 3022859))) (.fork (.fork (leaf 3022987) (leaf 3088395)) (.fork (leaf 3285003) (.fork (leaf 3285131) (leaf 3481739)))))) (.fork (.fork (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3678219) (leaf 3678347))) (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 17516593168) (leaf 18858770448)))) (.fork (.fork (.fork (leaf 20335165456) (leaf 20737818640)) (.fork (leaf 22079995920) (leaf 22348431376))) (.fork (.fork (leaf 22885302288) (leaf 23019520016)) (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 28522446864))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29327753232) (leaf 30133059600)) (.fork (leaf 31609454608) (leaf 32280543248))) (.fork (.fork (leaf 33354285072) (leaf 33891155984)) (.fork (leaf 34159591440) (leaf 2236563)))) (.fork (.fork (.fork (leaf 2302099) (leaf 2482323)) (.fork (leaf 2531475) (leaf 2695315))) (.fork (.fork (leaf 2728083) (leaf 3022995)) (.fork (leaf 3088531) (.fork (leaf 3285139) (leaf 3481747)))))) (.fork (.fork (.fork (.fork (leaf 3514515) (leaf 3530899)) (.fork (leaf 3580051) (leaf 3596435))) (.fork (.fork (leaf 3678355) (leaf 3842195)) (.fork (leaf 3858579) (leaf 3940499)))) (.fork (.fork (.fork (leaf 4071571) (leaf 4137107)) (.fork (leaf 4169875) (leaf 18321965080))) (.fork (.fork (leaf 19127271448) (leaf 20335231000)) (.fork (leaf 22080061464) (.fork (leaf 22348496920) (leaf 22885367832))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23959109656) (leaf 24764416024)) (.fork (leaf 25301286936) (leaf 26911899672))) (.fork (.fork (leaf 28522512408) (leaf 28925165592)) (.fork (leaf 30133125144) (leaf 31072649240)))) (.fork (.fork (.fork (leaf 32280608792) (leaf 33354350616)) (.fork (leaf 33891221528) (leaf 34159656984))) (.fork (.fork (leaf 2236451) (leaf 2236579)) (.fork (leaf 2301987) (.fork (leaf 2482211) (leaf 2531363)))))) (.fork (.fork (.fork (.fork (leaf 2695203) (leaf 2727971)) (.fork (leaf 3022883) (leaf 3023011))) (.fork (.fork (leaf 3088419) (leaf 3285027)) (.fork (leaf 3285155) (leaf 3481763)))) (.fork (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678243) (leaf 3678371))) (.fork (.fork (leaf 4137123) (leaf 18322145326)) (.fork (leaf 18859016238) (.fork (leaf 22080241710) (leaf 22348677166))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24764596270) (leaf 25301467182)) (.fork (leaf 26912079918) (leaf 28522692654))) (.fork (.fork (leaf 30133305390) (leaf 33354530862)) (.fork (leaf 33891401774) (leaf 34159837230)))) (.fork (.fork (.fork (leaf 18322194484) (leaf 22080290868)) (.fork (leaf 24764645428) (leaf 25301516340))) (.fork (.fork (leaf 26912129076) (leaf 28522741812)) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 34159886388)))))) (.fork (.fork (.fork (.fork (leaf 17516986432) (leaf 18322292800)) (.fork (leaf 18859163712) (leaf 20335558720))) (.fork (.fork (leaf 22080389184) (leaf 22348824640)) (.fork (leaf 22483042368) (leaf 22885695552)))) (.fork (.fork (.fork (leaf 24764743744) (leaf 25301614656)) (.fork (leaf 26912227392) (leaf 28522840128))) (.fork (.fork (leaf 28925493312) (leaf 29328146496)) (.fork (leaf 30133452864) (.fork (leaf 31475630144) (leaf 32280936512)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33354678336) (leaf 33891549248)) (.fork (leaf 34159984704) (leaf 2236483))) (.fork (.fork (leaf 2236611) (leaf 2302019)) (.fork (leaf 2482243) (leaf 2531395)))) (.fork (.fork (.fork (leaf 2695235) (leaf 2728003)) (.fork (leaf 2744387) (leaf 3022915))) (.fork (.fork (leaf 3023043) (leaf 3088451)) (.fork (leaf 3285059) (.fork (leaf 3285187) (leaf 3481667)))))) (.fork (.fork (.fork (.fork (leaf 3481795) (leaf 3530947)) (.fork (leaf 3580099) (leaf 3678275))) (.fork (.fork (leaf 3678403) (leaf 3940419)) (.fork (leaf 4071491) (leaf 4137155)))) (.fork (.fork (.fork (leaf 18322407502) (leaf 24764858446)) (.fork (leaf 26912342094) (leaf 28522954830))) (.fork (.fork (leaf 30133567566) (leaf 18322456660)) (.fork (leaf 26912391252) (.fork (leaf 28523003988) (leaf 30133616724))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18322473046) (leaf 24764923990)) (.fork (leaf 26912407638) (leaf 30133633110))) (.fork (.fork (leaf 18322686064) (leaf 22080782448)) (.fork (leaf 26912620656) (leaf 30133846128)))) (.fork (.fork (.fork (leaf 33355071600) (leaf 18322751608)) (.fork (leaf 24765202552) (leaf 26912686200))) (.fork (.fork (leaf 30133911672) (leaf 33355137144)) (.fork (leaf 17517478012) (.fork (leaf 18322784380) (leaf 18859655292)))))) (.fork (.fork (.fork (.fork (leaf 20336050300) (leaf 22080880764)) (.fork (leaf 22349316220) (leaf 24765235324))) (.fork (.fork (leaf 25302106236) (leaf 26912718972)) (.fork (leaf 28523331708) (leaf 28791767164)))) (.fork (.fork (.fork (leaf 28925984892) (leaf 29328638076)) (.fork (leaf 29462855804) (leaf 30133944444))) (.fork (.fork (leaf 31073468540) (leaf 31476121724)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [281815159094112616011870430550123876353,43893531317140859200334999466348547,513829190448619188720340998,304684726525533203746689031,244597423605448176702958263867608043533,421297380333118209837242343229279501720921424997936060725465452571,297767599082865471574570125482344321079,337644682622688423273183280481670402119,337644439144631823594504201035474407535,26611551472501694385986224773140597,20771693305280312827445610525757559,297767842154853557047076814216054706297,200727545010089187232405967261389066363,200727545178449032575217684647669960828,1911588589766211018007340781699,2535586541190792238241093783684,90988825694780253452124697431485980123169988546701,186104251986539797038821883895200616591,4476666847251496850742612988048,26611551468874179003327384360587409,180786690887054981592196098807461843090,149553809140661558738983695400130842775,22717804197570936019325552790081689,2795589178279578608743152335584827031729545696354209435806,42512821916204311943080085215842468,694494260031045305145744858446818013425355408697495743,20771485302334770792225081327620288,180786690887057399296261342489443832006,20161109711260945727245841511987968585144307964,205374882145587401819329993776319919906366941311993908968791991188196551659813,16227383606804815303860664960028966,2341300876828104719811335405163223560130855,19180040270022906191279623248289334568771031337,24502874215658210349864882114203946,180786690887057399296261375476134842668,32886730854116157514563312765433374896712696566064,297767599241321796603098800669432222002,329669314529127012267222960764056244531,20771524945435118148133764784984373,40161567950068951842328705229721912,334986226631124635566015799560618381625,90622379675425510653713573200652956527684616982851,15118074748667647539027185834227227592201152485278448251898455551772566641356832870732,4512193731234387650256232313994779795652781900015327449433,18256238722047973957065609879916928,2177945403340812686520137377560824216293878,8311249487872492916275710489789289454188874692632673429162242073110424893523025653900230699094527]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 38039652509556728961057906266161647890308187067496990548751283321260930726670447996430766066360839848021429474300198652793128665826189912248550482412638857902424292761255604196089933992418287006372403199161080511306672184123857168353692608530482007168261157768128818313648607534796217734473205504544656964798720392166815392903927186991210922767558915824589430136640441284182479657711327420924268141180349287704635600997684216951685878893781891772663849304114170967269096516810426521750250696002280747891899417970134174452764462957161988437227417556155926411996682376770552928778815210592258547116770810139330174607772544950418995012517560959045272748767398675472324219924105710573279393807130153139118751028674652068756705683823256334341878668781658285258467266451615595779791750041677050026224855542789358136287737559944604475723735353499895594100022931384392279865918021093141382904832899662321975325199019426945928900047651437148645053868128756467441085053146542087689421648465136062893330111142890860898990876927150850828655623266743418099559014597850739627079995196559227375475307548282031739786153602982015560963804029294434226310330648574270668448688033527705623723302554241365124510133047563471874752349581657792950389493514236971146304430173078844236169476974392053865734841906509935257167331951776829121767289915218920821012601478232279115349900394060416427220512061772893783897421383988501792986713438209418933634611175886264646932288694918620596598002105565734618677317514863707172593506092835724027222302251148721046909112647601911832812010236390214855770369167958664680289495209237043873163450789757464669156290424624398691104441864537481183024091731475647526476215900755521682838104396168076441808613958150160642658731371520963994991330555795621576861189468159260382166843075198787650363593654081733165951069601208572116788879018058213010348936138841279552854815547186179940696550195758666329926595291250425327296463401653553979598248904451321008829784956967366729400450126090642382517119840696459011968835533610765412873370934827395902974696523783373208621079693241315752022089047774664540176602036261976522045377719528467111747768193330977790892691638904081098026317460172783272629405868845863177526533675677638035414761492497812795926746247524809976643672372619330057639768980866601364542087338262692610859050295326201357351808111425266670906784052218254013781015179094916728868271159129788303465645532305578717764251001274298784890258942371901775750518637939245158177831312934898103110122112521570144877322494882778888459138261495878840231239935049000207259965546731653300075266395390161137907339752182071916369660659035498177014870946076971069070346263029118033311075390022865991424396080722057877534104974423611271558211264694171217858095326481672647531202461996458220524894146393952287572803845638863715856115563330868058682925702014925460036587107905690792964541428584523464920837347307313908113701490833419637857084819110286552992858)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [13782475034924253148806769123455899923294885538135035244770665517553820423441279455912,13782475034924253148806769123455899928410275073264386642222411646370446882406079239129,303295786807392867033617058683823890550001813710362118318718051109224077962255521562504415419679915681062132309764128791362376703]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 621445407985231409413071501616931936377206672302035725146259427122580119189201063367121944164552720726430392227489219359477597389660376728068440448178566250276405539856472008994977888521839727304327353955630009569892885676035308600877465910975709024704539547405278717391854646122251091271480595053894011159923239010890177267054193990069732485723345320252023920294316265375660063461346181898326540543692403389341238193231349674942349614131166659639715604790149890952800785574356957707256664213131402867188407314722643530200123294875834156500774526863536787928440477814098310170899927600441802651600157904671318530919473528494934583855877732301836003008049536093433804981993382782715173817345469640037600898668991401371024121245027845367764930170591467031324830023176971194977972780752072283985235742249337092816980260036837790455004686062246058607706835570352290885686748671387554391728960690702297334174091471946228387676547063734786211782190843357230341523674401286114112238556523829501998990341605978763456661298427932607039324750791767686727294451644341359033019855749166184387431438831055357719346877576397275773787360391683454296783203288911828675529487681022245070491518967705096965249076502368585746262167166287806872015203853322806653802593207699552949654587041803898016924376459533811248124630467478376938926751583356486857338609261568718317998794800647769026146029326573535051238783613125220805110781760900472443816157685945614114068193732087990325988258292641992039217091359521407559722153888036065214809418271906570611713443502858913177686992043982558586756618312314971866438177213382347829841237604305972848556981511567174104728167301904461656711219204151454160114911684837602743233939406641649538030077650634571581674504925180983846479973738821492590084495112293375536267553371301757867982594265583575004024644735669879990412145053229685975025973585977275161702464095946770517585597990511738646508254818074194137930801957316983475487066695091301238242537076174791190888157475145562320462549037583379066179816502451011085977375586495667634277923149401955338974702459467999594598310447191709772029309565187241732217991815089977059379092284709748677934885496589419155258601715759762020758538582403881470477697120815270698534159902839267661646643081776210406829468728911288682444498387148173035022602880968916758083074653932687750581434091000407799185067916168742433433350280833520442938635907977431128507562042318741395351607042863247523379799726701308426709232802248726474808224032629384262264376223043263843126715802059757688589516204928115615683936520182778790267556578301770651759975042586571049018720936118365787816533967650106788756858660291582961885842584548298735983446297201940075975964993200844939667613265330560694294062133359330926141112504)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [22068687851214777970012097658524687,40891873363221060489675871935042577,43567269502090665129625028923593747,4753999269073820604872522732566,281811994949073091083036218040371123223,34400878286054996355003299541554202,334986226631124635566015735788138664987,145237709852,3644650234838908657026756776991,19982861662626053416401790695795479808386798625,281815159004971260743622292214492959780,337644439194149424428049649083057312807,3644650234838908665822849799208,41216362200273177183272971102196779,337644682622678749505226878858565653549,147387618350,42269670743487100654289191162680370,310727143257405572244050995,146314007607,136650200121,310727143239329597863498811,133428188221,3347527697054309484932488565822,146311648321,146312696898,334985983202574757716887362800646362179,281811264772426257750606996552715342917,223676219365146526047016007,3644632100508856551023087981640,3288099320137791868688260273225,3288099321908733349556975440970,1484759985806680735895459857299617038740705919328588876,310722420152270789985178702,2991094064391856910206391096400,3268289863133344097525284803665,37929982867170267763798,34401264525765547754731697400452189,26936109646286007343011323707790431,43162096766047774152942870219265120,2308641084901010426155525582032168899843169,751328401830199965595201289394025873053751355124290658,220668398865760987745790957904384791652,43242750948432238402841872903017574,180786690857339584946068513693184037991,40242836255903469238386607994999913,29858083935000943687662457752917099,337644439144637868223602263186231661677,281816538773338266188432059822844941422,13684591875112550074611151833653605010181201983812579211873066541509076268719748738168105358955631,13484343090492839915812537691540796182308035764822622140587980619460589873702996496129455995065457,12883596736640751769802721564694327576433307030357535093380161676699684989150859710542237040481394,265862476172014914599720371986606068851,297767842154862020708585894520412968054,265862476172013705378752852179152278649,4440737483717516768917123525511822374702432783773274181967785686311186552398700053107962740183305774035997823,4912455596463784758257670165633,2341300878207387803441047987334787848639621,36348583891762914624395108503524486,297766625527204496884829701561064100999,4165497488814017589940740220717730829678639592949711973510020793880778988236441806671412273577844889901700233,180786691213871151963536491380830639242,38944762012252443247210509651448971,34887794776707811614253449079100557,4952060006904763897976056321166,41657524977320113908159717963498964063937754141842,281815565128544398711162796566763541654,35374632025900666463176820036080792,1646037974913891660367211717782718074461269982971172501173548422449305740267966126422466073753,4575714140242945341170752361626,4912455596463820795857493038235,329669314529129430118844100839923422372,29856974723800339286011030179058853,244588337076025290608459886472533021862,1377612577376640258427085588218072082551980,1377612573726014577452667119676556716020911,18590687098241933396201920185866099632637408176029216713082413472599678318971008680134838866515120,22068687921332918247504166001185969,44542568424457712653901311507502259,200727545010123037155373195676716569780,38944613459447729001544549563110583,372204367044940739490769006057225262268,220668399459952862018772237913366631614,334986226591504507170974256626002564287,20908427126314014056412224832579762434064651790661367257237280783580860388408027302948284414731236678037899587812334101435584,34400779250852148744550678072136898,200727545010068633427437175704557556932,18323688718751819635902542472594905618312070110734635116839033271621900853248428611381968605648070,170155869668251019964563625116552664267,297767599241321796455470796088134341836,508483579576746026239230231643444057299158013282094798549412296488362276179623884517056069281458660938961,319032975336057515630781027820275504338,2911758290802529200292499756243,2373977959347879584934389398718513078211798,26611551472501694331934218119288023,2439304197292731818150491250961225184875736,29856974723799453788243500499113177,2674044785497858175912212894938,51428221679669772145710036921344855847508180269354415813301489,396611798547628343559492244930119443369459572005562530381465130247,41216362196644038415060470910031303,244597423595537402833757533893366814155,580162520792537132775489274395288120944351455008925739181120364449873012240709863859602052588211821188588,310729505017107743263954413,580164162031584027536862215509736119697616060268639275491259203504066646272189577391277210270151942968820,3451269785194123827060411890865618022438231345366993449674177178539519]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1969285423052373284782647370960327609420413957794737855298315697261100323458993104521602235522672099313119182487745569327891225308391049239280323779432503811823553129736084565713235210173488846629069097588296865391324010725091164956550537197588736065957601690129542858940202632053721397266270701689201637884006870470129242615535810797118843770687594506478746747430847651976032943129992222929788304283412581639821766071269842639997766917172843657182767891988802504130621204878014936279351125730446895296482088464450026174997601237623455797499407746264841286981250429357334830459585912961292606031121422272884406920998704936796761099798733928638502951498302548197818930515928823751329927004519930999646836804722705350318008005589213415176568291800556883306250904084874625918166922430763147617902461632275106811863723443000941902368169433037324585245021517633574650202852449803085157798105503593549583918095791029862692018427240579848316684539241673892519287696183274887556419230935403785319595618537487025396193365691616272408042867629620848847562200741473211243634136223041238123237101706777403584110265717046108911519940784612680203531275820536562326812478151872792507369946875788595779491127563015328175144468343726922534423859866754172703458713719318549665156750774482452988107148148232680295595777004575967071937668820878096423226405222973778377166751983751260495608111109186421100221451412945957067506280268968669983270041826998873766663140610077395721755861828929886396242113971200076111425785190034789547391881894272654969913262101599406917916214738274943911995410408078111687374298626682714437122885303773743220329439004550835793441984539469604184204404023610439148395912861379619042025882607103086995945382499842776278825711547181178745769401762108855954799586374740207080662834096189494270192531463213153422778576989034930730563776115120993015380253807791084980476126130165791027825341267051026423170156006986907092427924011792806681873003638529900567393990338984725217815418232897751169424219145225412179354213901508731735494462054366742324431581373082976382365451580182260074467338883420992851551023913630729169544256073002566170568673741419066429519271209201531329684129644648125664652705104485740734330014162865779310102908492887545672085988493831856001052000562821111677879239051291787302035278874778371933300170517307532090841003314957742696481573007044288787938291475582843613338376198529962276682483659963804928476323643403141160115340038340806614145910147798617950298518126520466589752803624547420511901950970045754064829318394018500253600303748783158601460299617015479595063085593494221083221166063462239780837903218218752546558057383927014110138030978209263245854652218374089818499365347531430293433611439028022562922018086505272910505660961436818193978281678042886594595421283072641407110180652806097623476702064465420150310837034227205878143194301152832628400127664573970504957186006539841015937582565563329779419303701968941465946675340396995779443790840429852486086881827849618589275794387717187376852097490543721984749854541862909599389685992334071713743353847550875534959842425954378885205044631577765019577881271630776173768311288400521400441561787382354087860194284904371204752329560474742762357212770225601612015186065253647219846418482656315290540757830101110380)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [26773830562415132305771025156871716,508483579576746026239230231647967958821034602951384824286671125938994046546071899701310504649142145488436,150107657984014906457313627935497466825213884516021538251373446817878795027148711366204602604958357045,522111457427993359331168435365623678690003246886793918091890393302194960517495297404034963971562027822824237591270970,265862475865002157194043504385235359295,38944454997077333451023074685097536,180786690887057403723516010550748517991,289791419692923541869961864077247125107,18190189529008219779663150745105004001921281835658643648480107433009071002788287398372791011088031,30506011848043778158188776342066893,34401264537855543892709526683784912,42837340469862738669863241236420309,43486615319706200879726026239842007,18290313921317012439775417387581701757293283610144111747071375008375737552434254924155117358913243,18423813111062069319925106244217298764455952642791402545193065108864626285295544958531552489346780,44461359499843887198057040104986334,45434994447018386152554990564087521,138791065314,138790016739,138791851748,138791982821,138792113894,41944676733798531495709248820713191,139865790185,139866052330,139867100907,42269195287456958222492404841289452,145236661997,145238759150,18056690339261705875603164759323711603986732045440053520595653070644123387525848542629098344781551,18056690339263162899513461888469406994758612803011352850358417332520182269926997363996355880654576,43893452030941640426186517068977905,140937828086,140939400951,140939728632,140939794169,140940449530,42593713841115384949275560861865723,142011307773,142013142782,42918232394773811676058716882441983,143085311745,143086884610,143085049603,143087015685,144159905542,144158791431,147385390857,147386439434,147384997643,148457953036,148461098765,148458739470,148459656975,18457187908496876516052231329230502625474739143381925914960723372110789586109718645758403736082192,44867086978116139380684467528079121,149531694866,149534316307,150607009556,150605436693,150606223126,18724186287986990276351609042501696639800077208676507511204103573088567051832298714511273996949272,18724186287988447300261906171647392030571957966247806840966867834964625934233447535878531532822297,42269848960903835281478738002482970,42594367514562262008261894023059227,42918886068220688735045050043635484,43243404621879115461828206064211741,43567923175537542188611362084787998,95715125482267576583578257244383516447,127616597381139409817474135336864093984,167493437809288859307717168816780908321,42594387324021037397513925176825634,42513000181990477314493308056508196,41865151564820039224544776565167909,43163225779453746131677400647472934,43487744333112172858460556668049191,44217594224227918884573400583509800,43812342201985809133755960339601193,44217990394058842542234905365321514,45516064608692549449367529447626539,167501875925639862725580610421598852908,40242836246231619887554211526121261,26936753373896771997326899487872814,1646037974913676747535710167424413596473148897073073991770993727961497787317260314468390377263,36672854840490146402280107889760048,3723878398533908730527935633201,3723878398533872701730916669234,3723878398533908756916214699827,3723869935610413541557664487220,3723878398533908756920510715701,2674044787859293618926168250167,216680227991626147812073671582868936504,4753999269073784576075503769401,4912455596463784758257938601786,3941811461496542637806823085883,3307908780684068547398021355324,3307889435804919377075756275517,3307908778618033211142551574334,3307908780684086572792720856895,2753282622960706511864854681408,4991683760158784831759117457217,4991683760158820860556136421186,3723878398533908756920509667139,3248480404358026903089242707780,3248480404358026903088705836869,3684259481425906158219732588358,4991675297235325671585865275207,4991683760158820886948710455112,4991683760158820886944415487817,4991683760158820886948711503690,3565412400770423373424913291083,4575714142308998702820923479884,3288099321908733349558586054477,4753999269073820613670764812110,4753999269073820613670763239247,4575714142308998702820921644880,4575714142308980677426222143313,4753999269073820613668615755602,4912455596463820795851050587987,4892646137688395506226247964500,3090043418600422826861503715158,3803107770416750586911036282711,3644650234838908665829293299544,3307908780684086572791647115097,3307908780684086572792722691930,3248480404358026903089244673883,3248461060364195340917863094108,3248480403177309174984658392925,3248480404357900795702069696350,3644649025913053013600563107679,26936159182022499016046890506032992,281816538773338265745710202053815703393,29856974740725743464459209144702818,29856964829951874714095794441852771,40891843652658051479112226904381284,40891873368057206489992163032307557,40891873368057206489992155247581030,2341313509524280540927540774751361975097191,40891873363220765035519318435796840,4165497485533141490539530567024372891612121489318712322631479556179667708114492014057597397863266511791167337,181245115454917082018488752111769658049384592709482,26611551472501989533895802172479339,2896650335649181557428597256690425469671276,30506011848043778176203183173146477,29856964820279139505146324918507375,50420795537761702174778820534285302729951656845210152199329649,2308633109533045621389528261846635585476466,265862476172014914599450145013847562099,30994037599463303600923770914543478,2308629782974481707271758689476028361086839,297762730888598233683335595109912680312,157130338340923956260304210153492876997173915686779,29856974740725743986936147869996926,265863855375867962913309200399693518719,372203474579307724337596985681841821569,5531221893601067047596593882825090231511881603,3479275619725248328983523385117586881175984005,244591987919657472651178308204752181126,38944762012251852933385782236813191,40242836246231324307301269732038536,18912333322331181515754800965945748105815398282,29856974733472188510733840984479630,29856974733472188510733840178255760,337644439134734347909319220987038668689,353584951541336113086410922290035365779,297767842154855974898752072271423084437,1341088528850242282008256309796248373500797840786724761,10986125392613375762481839445478491177377764888587490826138,297767842154862020560867822343540447131,1022704966155323998804744006113006336171496289245927960018763871081104589782583032782518327202,163707363415856723432928767806787417432286672885669,297767842154864438117377160821046515623,849445816059123958796401291844090178443178,1017796326450756385323303527610906519970856638473639853,40242836246231324721562065900443568,6277796213569435513271896613199638080059789367819593193400,149835119494100615116020489715434602293163841436926126928408860923767449759170270484036514535677466554,297767842154855975636639858414407653308,2341280274929994897358997897899396608464839,3644650234838800511252675729354,101033011466776199589308067765889013708,1377612573726014577451486401955049738344434,37021686550488166262002644345924772324744902149516801789527527810492947207919697248853533290199780135142911851146040423061503]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1895915007324518331593375395667689697435809318313700902769450209486632648460704992290111630261367406739796588848877166375704341445342132741477234320822793437563650537354617662245766370918664530709377520998515820262802030945844172242324879665437020440609126734822749125064045595734745239865876077386813864203567858435716677950428633446332922992259077397230863522697020715244505236752635667776882112501470881825249857635923527768335825666279609095818725404913247802082080908721748045079328017992109674011381844571072808735824713197507522836826635790947316701241288525151540726042724827080887706197179798995166183389844446758678470390236569452984158030880894724055182937389843367140903950130257579160890104140079154161111555038334387169440068167643797830881713860635296340800488279043659813925950387397343631996749075583693565886290276822180978977815405238152067708444100571094006444080058775335522322650326945693472224427033317007203997726404948533197307349780605006578938280492980589793108606440451851263660897913461173636882965767550572903954822919308901919834292727820924552530442861372586610229499474943604859663074313813597450700797715345248871061111423354363416451628766704129273294317913719735965754107117286824623011387045802431371294013753497966771374095703412895876958705100347839236662228938869530215336041935821206404651184462817432659848671324563535193613686219471738216049241254911972365543917756445721213088733367425710246506085535127880814256063059503537096030192958643020468045469793742117377981155156725437543708106623130685116634615981159141300404894693528954620108653022739791219416397537837663995134767768267837332081222317485324912517936888414741553466383255459387152757354298426156909209240914213408613798713803488037526271079915106374860798521165615020723788802824414196317279553564384540773563080422748484847110072923817250341800965957861295735274178604758612887155784462170615086161959178584451229678484814970767961641964499559995998726473994287785168350717983472848475583196404465944864394844094721734878975012282991206425469120891763781901779892029578139502461029022711178642957068988526353885313182450363091198540147143149238140175371538404024090096413423495549786140817864007899968750643302397507319935972225156527183303738188419245952968514849927407300434406023997231543395583341349955649853244642725376819271364396035916978825873455412443430737795728397039043872754875815550904763692968744078630223751195698294484072688729045756994562492426247026162704173704680348253211454832709944185663394661337909293389136986460600130224304421069730638853345619805945199870068338041220219929473278543135902949828850578348398705986816547537811046509811278394254667697957060984141893311552933208685814927782338776534278376394357149842736554133343612135986985810549641959599812390096039888921166844827151583448919494299813578522988507398184052572337590809245853209933750957296117506659694808513161031612312532492563488716414961700969574770454617582160050361119421836442634596574998382317106819304594749122484092499602840529627462239990352808791696250699566854567372556991294424535091727135367227814222796089944476218099424955614659752620624979249947053710077788762087491127973933008399901258577070789355742284722398733565543880711842380690467036447376774546245375460353253812394288136250214260003967830953210265511882277925681126413384000372590041437135763442887819791719402868791181747716792217602635774850210390866243997633548247484358718867005982889986510440079757838501429295237852145489308415619801175706374957514883848650638263458920065949078423695094401992397119735836510587489682366216696294248070286990020902747522313215100421804626288987271145536550347729437809363142315132683060988350325)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [372204367015233805325378681560091400203,10544838505996790878585371873455051089480949450164382472293,26936109645077081523396694264649861,26611383109028836191610010159290504,18724186287986990276351609042501696639800248860151532780817660042527948642113549864088927868131515,40891873368057206742228918752417981,337644439194149425165919412031439378622,2918337352985941592883281858904180409833663,40891873368057206489992157663500482,3288099320875715681430851164355,337644682622694467902191211262225815749,281816538684205374434173162794622654663,18457187908496876516052231329230502625474910794856951184574279841550171176390969795336057607264457,10986215180696546966474573533091207212052285381694469871819,2308629786381926529147720057935600102414540,30994037667172446676390344030886094,372203474559489802933572223882201471184,4991680133381362016668612303058,265862476172013705378482625205320030419,7780066988289257278012759020412318356858871768817668612439665583185238793025913430193702213180175330001918166,281815159173344405303593612030386641111,40891873368057206490011954241607896,353595011675925481313622101479824365786,168821191800840131848027118312841203506587338119389,1646037974913891660367211717790945597247876013181947347086335174974219419596134025739209119966,285803329839493228493781202322612230367,29856826164950110498593756398721248,297767842749079284194486322639906281698,297767842749079285079930038177964759268,297767842154862020560975913133717592294,5467043063247482092334091999463,2439314162932590049890596039126923661973736,10986197228342924286786952164920946239588656634132868372714,337644682622678750243096641806947719403,297767842154860811782766282090261518573,2853011777545171869053897302618575758235886,163707095806940261822744489964713272613484205709554,34401432955729326045929113350576372,2373934754001716723890069369864713362086135,2765985240045063563448456260643141984327928,180786690877146625427060645501893613817,3248480404210543035688134416634,180786690857339584945564070951157766395,297767842709465202494686367860962367741,22068687851214777970012093631699198,40891873363216485354801648857946367,348928272010818129802198241841128773889,40891873363220765053538114991790339,341258444614200919313745958197302217302307576102361349,40242836246231324307301269463537926,40891843652659379770786331343198573,40242806545342526317200218160273775,40242836260739172444787531461335408,40242806545342526317202417183529329,26611393006504373730557868005103986,40242806545342526317239799772649844,11330096293040006539402480719477573655202961782,1034939117892732814148443254439272822407916878587916336344576337551950755136140499682777471351,38944762012252443247225932884711800,3248480404358008888690196355450,34123755428367986646232922961943773076610924419496306461264370004019001872093470773475602849265497427320548465020,5358087406120805716087221328253,2814859607507293618933214021940750292457854,446096283949101959950211457,11683460271360928952060639893887364,18057399228777998710070103137771495792602654920582771399630901642562639359276419741354209463867781,26449272401930184010181749831211398,446104400660633770826766729,281816538773338266188432064228407646602,249905249059174629048298761330619095438,269408099157023010857464874322448136472502234062625168,2765985240045132897769147393483157471631761,3836087548218650282393803440915119821295819157,285803329829580036330057194135986018711,297762730957922875883280852911151651225,29856826164950110480566163481205147,269415772397458143863466829732639541073837354066745757,40891873363220765341772897511545246,10073995641284966779985267671525976945569127118210115458275637124427340102145824150297452040896651913592936871,297767599320549959117363138262976174505,200727545634048443732645679314963470764,29856964829951874155576872342690222,281815159094115033863545688613008447920,180786690857339584946068513695331817905,10794834846150292915268020629002363708123716018,22068687852419423748623281525496244,329668746621658110463587248389175548343,42090544034732784305110724669764953647381375540956958471485076443233057384856838960806967974168535100681277774265,42090544034732784305110724669764953647381375540956958470945605085216196986504387035560732765145180666922331642298,297767842154853557047076814216054708668,2308629782974481707271758689410057663420861,3723877189608053087101741963711,372203474579310141894088338353777875393,36348544277681657600330298464147908,10544838494668413763817148472316243839324755123876230601159,2552298233192628668995632914133271781319833370087167861824295918219284838208576329538544320428798691358336409796213840328,26936109645077081469344695127153097,3723878398533908730527935535563,30506011848043778176200975827376588,353584951561122601090581810463697344974,12163153803728328577565910284213938512085850501961129138641,30505942512518736502702754286442963,40242836246231619959664587495086548,63734308768065596021978095606297539405703192219909249686828202860102785669882621601282813306779247453048433383902,24503042582760059558288850816506335,26611551472501694331934220267067872,42090544034732784305110724669764953647381375540956958470945605085216196986497075875856489446929533046660945517025,350936555684355638941192705867319155171,40242836260739172552926703639763428,27098557110553226165562959485934053,26936099727048771907200412662766055,297767842709465203527830141179799804392,42090544034732784305110724669764953647381375540956958470945605085216196986504387035560726719778176802033473001963,36348613544294975356118543554845164,354245183993957794326849152608494524910,180789044280397931634582743388680100336,29856964829951874786153388748282353,204721639615668693855384491907104250355,297767599241321796603224905860534770167,180786690887050145888953636101090941433,29856826167367962083766625080089083,10986197228343682724466546440596937436988037650616274917886,149834251643428966331658336724817297519034687606914686345598468663367927684752891600034693416101190143]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 955896896546945495701117894765710376365120849071026811737149455056049726023987379391583463274521722751967234128410704165894392853776725062872124119503624957947677604387792225760197085530206985732321598720277088726457566308388272588045892425387284096283467908085460473294594664359032328250098582241226990790822063455665413920878070610895331996838673478216307414636013134305857647499139039516420744548254726307046286495505443796723783420570863386839996283079458255344751638124256781159907234644775131603645290255407597967399100999722046738817048239294081863421044149996465760878361572547958360884725378061571889281666952146772441260754246753625916362675722994680441695131140548144681028152368685412920981370639304452593259846013641904468992437627471388416599137035976675408343222035872766690028373706026741121718645816851557230393235373814894492714751407821966808650347555480489751017714546924982877249905922668987245461161365123445564738200655324292222171308237559309102495648741225288417189032449267873841238225382580448862942455834356023727956458615841882377881091317509502186355018017920235095368681892283972795619039839799467112194398499865038187387453198519274466042027071727008928633575252094767730393362414493570528510326162877436654036585144917200319009740987683569176479022822738594082005345500950729580036411622515073582083186165820318016301513529553580197813178877645416650515818866145093411478293582375627843625273744363499348623390664143394383878180974531160696232029242961673444405663285933430133422603296005488243802303072706701266206504393401338824128585981156019388563778648457436162126679402442166175468841524959974601964958370702921733054996557449324291789884122997371402552188147151345243549804057061391140149302489658277508734013310699976622181762622257579924264483647416551297390209623528689947635404368667581087773557372707983529173327592001319628537263549317481667726807346310413661333505133783641917865900420681218339937263088647673054803343976753231771789203258039173931053248127152269700987227396392424379307980067745990843974626091856821811295327768542340717619863569501525456195187733881960754447538146279387502897113338422045230504334988704214051521703052149047714213029314836934692590683833282380834482766690401795779442689319048515006865506116094283458617012242728818376297156235201651609913364030415341706261497423447157535111848632501679161954006223087032868714642948697653800285390502910686951867762839419706185784569202310224797324007001209565195613216374091168762712391592095698084130167684451165127982430043552696746531459390690209421496752097687791525425178546196017991058050735811298874343739562970417486970684270166503079074542052049262398204347568886531431397327237433710950488708346865081531772984870645096253410348539250844423907844618958821353787278485656417900815778838553213913940746415614225035034235626450422783907062692927291316433429734957846358186583030122169074744396118183453754378747054752247604035804756273085990628138838557351354693919009729227421333830197584434939290496835756016864090332717276553259426629956142177357562076305491889560016945489845004353003683624261181342865861210630722971411232981905559158790790250400742844882476362688406023065539937183437423068267225712986346469322856435547556005558788216887943986863231250424205382177092061779848436940887645881884)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [18290313921317012491657511475810043049641695883016073158736277297004577423565170599045273871292928,40891873368057206742191543141800452,353583896776796470836774495817057769990,281811994919364948582176132473665362441,227315350279731086245170045999448267277,354245183993957793293813470082250152463,34401432955729326045929121403640348,26167004073198720661720401852434621406710328234812580719538091874244075582018354780708,167502038204720104756529083238304881190,40891873363220765539929073771059755,36348583901434320983144962203851309,35537218124944732582975341588060720,29857420400348812579478538015906354,40891873363218994166107038874835509,40891873363218994166107041290754614,157130338172143902267518732275659071711016882805305,297767842154864438560044946779058641469,508483579776994810856876289919967393995620298989100625321225531760213343275694825934765307356355775011390,4165497485533141490539530567024372891612121489319114277836868330756648907226724196793339892254797825537317439,65541145361567965400771174079893574494383923692132675236974547597325399636124318355002286850113607198427169528390,4991683760158820860555331115600,904040344814216246511890287541567807235314452946590291,38944762012252295673268945161787988,4912455596463658604682418625109,40242836246231324739686415571917399,281815889647099267244372945263656180312,34888101777375073651259213396515419,265862475835275876673440246468148992605,4912451970867007552095396338272,36378448070178422731108601503016322161772402172551227211557507209735901567072764321505786880982363863992280128097,38944762012252738467188707617675874,4753999269073820598275452967524,297767842749079284046912370050229869169,200727545178482882498184913062997465719,150927877005820472293844585123615593169723749917624682672317054397643896634964050407798521718502431353,3049098175319061122623029178705868187835002,343610791803286033674377261040223230588,22068687892318255800852101250423422,54455112777958980426374,1426203646406363384273394834056,21905774902143333542426947486849673,21905774882800077508576728058010250,23853123972658047144816119916894859,3644649025912980896623501023886,36348613544293942338454814940207759,36347989618887069755918813199604369,36348613544293647046421249882331794,4912451969686361943163406817939,36348583891762914606380709994044052,42090544034732784305110724669764953647381375540956958470945605085216196986504387035560732765145144638125312678550,42090544034732784305110724669764953647381375540956958470945605085216196986504387035560726719778176802031057083031,42090544034732784305110724669764953647381375540956958470945605085216196986502393193567055391335824956331911125656,32453915507237153225034192329906841,5308427139790646515001352919707,5110356733504985671017493043868,5199430377267353556949168986781,5199432795414176724581936765599,5397655544949697129464526445216,297767842154855974751142090884727708321,5159816296010221388152397011618,5318272621038750063339484912291,4991680133381109799695511460517,281815159094115033715935707226313071270,29856964829951874786153388479781543,34401432943640363051731204000979624,281816538684205374286563181407927278249,11683341414609014684498372260436650,265863855375866753692341680591165987499,20445896999212123640973902074780332,15577564092362419610404890259659437,163707095806914341065451069378168037565557275630254,30506011848043777959997407119579823,180786690887050145741343654714395564720,1341088528850454624851922841979053470536624866415876785,4165497488814451494901479853752901986890981984801795222322308599209146547643958388347976667091714907220056754,1341088528850547207576482719795803471126791082954988212,88431287059663199561875624992787363496953995434677,1484759985806680734566151157740958848232116842340293302,151201283346409397026784880027891406316605039104598228723589975493270027242746046441370851375849773751,204621648525601571337586618223614160771671452457656,82974010016123580848222050090062399264732648792162598651867101697597456539851028015460456741491458612314075404985,1341079759840499971006083886958106937775303147144092346,1287211731689061386545984753071077159515751818330380987,41657524977319448158416254658033963592196535982781,949715208531403476319916872608925580671248995217000563041951052902703996285005722035263473429232247478974,26531254490491044862517800959964031201705779517134856879772806701070120135494331374271,25802753655906396460923002744905211611714876952490304559303377047418031028542378187456,55635704398676391729857,26773830569670458164952863059581635,4753999269073820613670762748615,21905774932368840270103697900542668,26936159162678652884555691091958479,26611551472500956498200064340237008,42090544034732784305110724669764998114259838802572951131305447270175893074720924641635866260195916702020794424017,344805736732530969027467056494714500279348228431519403798405746231944672156508292296374121256597482417547077553855188,337644439134734347909319231982154947285,281815159450642974103518793608595774166,43242770778445114142980012639427288,40242836246231324613532849448196826,244591987919674398055284646012853328603,3723878398533908756912188168925,40242806545342526425350395924060895,36672854840489556052283616873847520,2765985240045063563446242651354296838134497,45617381099067887196261946242630955041251776992986834300667447303192735315435281922614083788064604353062811560886219663579878,346270140607149570930146650425288465127,297767842471780714951839303084682517224,281815159004974887521045105129060309741,36347989610424589054654002088647406,4912455596463784703273764952815,850780496270947030184113091622970377538553910440664842034571483892,30506011848043777960028193713593081,29856964829951874786137994779204348,353584464634741726735062828236680895231,40242806535669791468611287131790080,10986125387133502847823051245416238063557810284457965918982,32454083870705731396463146419362568,26611551472501989533882590584609546,24989711464845308805800154712644363,43243523518530599723453031593024268,4991683760158784831759117425422,40242766921588977184368063338158863,297767842471780715985055144992405723920,301056916859746096622607122,26611551472500808888218682208197396,38032207360698450613128849332774303244658758252387151608030826739527045559743940249848225161151176646976021306133,38944762012252443229207136328719129,2024926666512150539290391170102275380367340508287182161222188814452618521439083024652198583067,12132977543426251674782930830709785027156679452,40891873363220765215667701577128734,751328401830003919081732646544003107712585819937151775,40242836246231324793692236832840480,446097317110909466358946594,10293795225288187995372069925083231319975368947471084092975616640460919760815502608272386065915556427791964964,168821191800840131848027118312841203530778204543782,27106119368995505450726800639470417334150880422222840997626489172546295079921282623158853069679731599016527194033621569739560,40288013329350044785449,2308629782568823608051042648757317378775851,44715231907040337173294,190364379786527528689797573576860951731489330010927,89936665393,2341280274930123644332304671070783234546482,11330145295695090796410666288185233365271649075,2418055008074203524124478603369838080973480079665487707991862505206607979689768588894478474145824726680241919777254183830883674463028,18824324433768419273541641257098037,45600675622578395650873,42269215117471162128203851665414970,2341268975356205878203607750531360696507196,37930559479656249826110,297767274564311812705121484557294508863,37930559479656249563969,170161630466852544761167226254355077955,30506001937269170889504483959413572,4991680133381109779898933353285,157130338308266154443240226799142852143397593160521,281815158995067740428888890052562918223,297767842154860811782640174700135717712,304683694895105715256171346,18256159460038783658699160801516371,27259755325075693264112599175022850791696682081779409200242236354722209242446284561239,6848242816533027575343837897979105034150660520515766715980057996565336,348268039251119611297962568813996481369,150108392254019350202870954805089265208849189431260122753783093445827791158379686904099002849482087260,3248457433439234608620227500893,4991683760158262372412042156894,4991675295168948019971099368288,3723878398533656487157964774241,1486422505706640579242003248976725815696226,82973954967676760689307907303309052462450740112833879262382266828971370523792272176417967294862798815370009484132,124242269616291875014793289422801062073592977824613,181448059778641439907432735099429428070,220665883629064880959728941110247463784,220660610093621954070521570096199375721,12533438077971378964404104006638171305441074027,26611719850481367213785215750380398,35420883234627208649584,980554908393378670689491458931,170161630516370148104082338084549237621,13143681514011552953858130199951982725437948920181880724344,40242806535669791468540917581388665,167497575985475619003102206428257196922,26936109643867417779956117622102908,18724292214854288362325767409908138351732321468762618594964799937897826500892468919971446962363262,27098557126268228784850818619087744,1069699889406013868998261840771,297766625527204496884811687158528088966,1486409877147907927196495103754901710281609,11240887863074984793343324156646982693093284748,760353910901306385837898070803620606136873871119293325,43893452080510107841643329035017102,1372178693654796198923281008507583735667600,1341090720299871451215450032777919323526260690618063762,250567915559458273633900463311363873688,38944762046103104174284890556079001,508483579776994814836008556824199569733506956520860171698701612913143601457430181098678648390862298520475,203392248152229987231941278001677835166,167499441600669652384740437931504212896,40891873368057206742228918483983265,40242836260739172444785331632642979,115654519420410277880616803158842973102,12359313232959697640099936883613318500259034920561497349039,311057607351445709300132710867997957048,568963797081648111723187767285256027991104825316307349026803239634543748209358848750073144754400202431457,4660951425692861331232872866207895980241071184962035227879451174958351666455443145113196608076354686923414526,2765977263703344998287411532498361608772607]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2230306293441816095137555907022326046537777545728969989295931150363684934348172585123560578123562777218739832419356663722465688173704566261854600058275646636132967952185259323384479963011381450773442391578028059290132665283526548015710204256094131415510511224135824903673680107810882192344628073717639941254005544858659059229608530408521136264158331158988464114983151435391461310006695090489296145431335805147777060676351050464474303145886931409367272606952200536498862521744817359641393903455937580570816482641696344281066638549362222162836382910973510494211920146290428063562064157473956363858436569667127039582318391193101158403519047632520521245552233416359796101835181570642964114303030964918586044364392813454506132613298870624042153597806570991794727504117220669964424002028501554998008215033249316380024381466266047583769168197695298570160937908532585916337141268267424582389415251877847855078560554915361560490405148471670036965834129124954746329900737367573183752576632229679774139871936930158852655933341397011129853242910118240716554367253376468593099427150259832987291123499860069074953872678360920752631608073872552279033030917393066385909538750390570482992161309174584604086265986834207518583988911543110143719207458690996374781581172058696609362592477214346467831703611627702780345256534879191481910310071487157926809187557573315005138522115787539935121099689874973767429348080060082939540274059039258100955085814514388152164590291587165130806244928847915476210670924566356563019230136194251040520762632634666596565091309068102834180916045633285760969799283253479278712596029218889792557746920753817559144406537185116853063785455953170589563256803063274565977393253205294198427202874196039837137790066735872082936762697244349740505180272355068561094304498253412093705880243192329685459564107900333099333402325414117590386499190876725627427145069505616681449454247131179475644709497397665099783394495424472219335728843712003991342893803521375975955685262303911272006666238337339656433690933716715705202156775080474058004866269284410233935082448825784439136216534505174927341103517148040322524778852665274323610675947724390672457361692545712249629710402716814957350063961062037663233518850809227967372839509059460878040453673014322403285451789032652404523499672417477150097855445427260891370491699940983937694632976598146153156697214314975433692859160667530765172120143395350614315590777105226132084463943630386019868894773984377936188876359878174566230208350202574957592708983604056911034654334635441752981492694675234468859700620887894898126934005815031105066639448492644501784702019841190358269142723207738346772235834878351907313418144890561986345053030094431679980527034533163996463486482439698119047563932139969015492963276041362046142406531170739658159863138051435258678325506475355931727409615395705280566089836467903193224070687096640619088204423458364521500282636277477464362590683851881766285715689084525328023881011212871526050429890834086008525370483822882318921868873217499901298214629683886236722023216793513974273670903166460484962377995153529518383695604630500479750041387256984521665810471496679882755589806906227664737731315185284667058429649607017103862251457545978191370055214787245739792520374443348638339524125660201123362701698166792462094524867985330139580402947245829021330256278223047661094047580228335292141369399493651140128066137936534919714159843315589513824488625934158011559563819732727760677166614916241089305889338810285337710265688217879847867388091228362203650553839660618177635703650801659942925647023813690285228144004854072693485277002040522402819573036104762649734847589640741185666784268694247504365586282604176613902216071699606441522368374773060937886639200240247377175962388563260463182935811213447025303734779773943655088451684233536364855699562760744946696977779529160237224643032851953856066451463747573724408516418534054501291541662200)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [69453588510943373013032568487642645541445481553108025012604044906055376667750870548285930515992779896,289791906777763158809924318839562706043,12359313232959697640099936883613318500259034929358932548732,3307908780684068553995091123325,360822198839260166544340012300780955506588648427340595411904720110725119029326259076433666148461171820846826151326990895411207295,297767842709465203823068113952579787905,3248480403915251002112605723778,1213337482574079236050416886912039377805979827977821617514705496153225,2015838965483252979420170494325955854148586923985504904908794974160318153950862474,3248459852176353591022632311948,2177945404801116462586411520497713007828111,2308641084819890700932639740295612485344400,4753999269073784576075235335318,1607513326817116816081049305043037523398722384944012439,27098388731364037204315770187914392,25513157709174282682218376104739414928141933905928956340706466,36348306535165232581810368572038311,42090544034732784305110724669764998114259838802572951131305381416738635157191828639955294981066587879004985990329,22068687851214777970012095779478716,69453588563907305594095759577387317551323454557203740471317484212867719490301576253923732968741903549,26611551490636024528170818059115710,26611719850481367339888204340010175,3248480404210452950499029425346,167501876292100340451076643500984900803,754342020436815607909545576551350226831452612305624287,4991221952191477257376868970240339057158629090915298744487066686320944484846278594343563301307756852770086112,2700641055006952283004910642276899954892003,167501876113827300435873758537426935017,20446709179769244675871635489692906,3307929331389984325761059298541,99641144941285740766375142852618590250135326981936789975211249,1807747433743243803175615330208624220183795,167494411364960720381014771497918307574,281811183622982011441178835392545430786,40891873363218994328236625460174083,29856826164950110480574959842729220,50621589134723390558642050883893726218864916970836373746588943,43486684641930401233451228752944401,13070103765463135331502226614322835946057890073998031691027,43162166088271974506668072732368148,674831511561805791955566423999275538986292960191158114036363334283747887275216646592632922682473751755709907839589655,289791501060241607873256039778228804889,26611551471292030678585439728966938,244598397121478144435915899863557381403,3397348246354480495756643602436678826745666679997649883737837779819809,568964071289016462530534584977213885560949052126769226248596103268704362394163268138767056513648723860987,51629064409290104238910198254025565039879201396928925612285439]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 132738148039094573054464587686727693406111193946930796869323404963061586041091113299079775869313393062022472530551843948064574111882900824992114743682199971372343910784729391921565706284921915691236658983891621707045561636110324564118000718532151553776101882380314874430235836635395660716266071803885500325174198387351487548197111860205402254139116963588210712533190541403115235712851148606726005653857913900852258225626267805396183937749348488192119745292844999431513260326268668469936898975097424865085194534287692722179680182028129074612858261394952701934599030864686234538148928159417497012139307725321043756990243447995106012840365049128852948802306534187756796755280492641298021348121160180916633557100084784569242512305023618020246740802389535806471357748130819021932891277172617738451988932938754117835122447630798146898434166519991172900313983382799863756916170740079481499492680445714516031979938951831065797000239617375897508568675164837045565035569982087388548711948615958484113345694359700445891916894591150017520299968596490679582309670403560176904407624027114397525964575359680961642842992474040562250811748594239780680050374253162084803194867333472119881887624339536657210537622139260125671407798315721277476694298266523053504185863565515142626871868017040443879216403318653251898208239045009533054599685405110289902741780957872394155087904455258075364912920507262124631637797595154852133640531323335654862408167614741969114562380755604888967824305920770797070709994912477295201261055276194588214760397014740937114089322059029730804997303780711001163187062353309293639107099412185326269548335089105618405957404820856786570017508957464657459350686932659564106673299337072015082151282975247648604450985746249436473435115601135487540172681664031369606160885120545274431521148990308142872218372982445177997674482046679244728710644863422990916313912108512598226455559840122930627818707937830630851487630435275881202713923629876463609058151675939594770535412164650513352699512120071162462897900612956690693157867937183540756349653816162303877167663464226059377641393484729965259955420290897349144429387116594915397918587230040650919567312872515176706911966613909716938571350892923485000595259670109003388490017821831257670467252489115799177257833921233245872276997992443930489701417455752003663284296609257311745670960690345486409417948827871250756344253759059017289548743240380125316420846457441487441845954246123164809131339815992458390690808410061546831254563709493518077949667438471664646741581643377393402286535939487158976831758019323327542821724736479570595029381779157795514591180358629361017209852103519048772409002592675850407594287870862280425960733176821890302506666495743535142553462492080469258477221792203843349120000908533225242662779016178122321790397036355233306464921898588358601987781777528488188905222158303680419362738143746639429228480987143745969597169466189794744194625391012590572864788982054229602717065533747373209400745954787918618955444)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [121319354978374359577964099074269142554329829449263,8478225339785099284375045765832095590139590575082850476397864013458957647842870864131813535751817,46361391845187769281688389660545149242772534588993315716950236781626858385342239145045133965126031498903152083025156695498378,5268819102129108300886286179979,281816538654496022417107622021683224204,180786690857339584946068480707029900943,8478225339785099284375045765832095590139247284107978933394901284843040628123836074796497141604131,8478225339785099284375045765832095590139247284107978933318668065442782025438993384178828959653807,1484759985806680731905747628988131621336072186959765424,8478225339785099284375045765832095590139247284107978933433012909938185736031734030828855181287406,4660953671999422604108426072002304551812565140769989858397152871656448201439143644184079454249887946709770239]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1192335403149007499678992268015450960860950030545388884561422481963612811296276555337241473816932141185973000775762255599079496066048964638978933384213492297784779852275163585258446329944737511719640876720624764488093830094493680791846025008834759293791992142446327506314314264538123213060045769794721467391866592879795948145749307541467696968725446686337565028892267449592685348921166633404224853378541720654512838293835888235824499723096120875413259428332547789188145843161691328326171428449779950558611242778735020702911601604357868937774711851365075261295713304525409644529883795522022223748375071317047296484987572529843770268283925896809318267194192578249314353926712485979550138330421257967760993932136464151736655283477782265538074637200092438161547918541062744076183971097710726712711116661444411118615066486935427647057195742615689400769490021185073155750083144886449582123826312102569134680910598822877249766139610995752306861700369375752741008524464943226109512932263527839504317668207359440386571430554751621528798395346846282812758825505875940310339957181523067969321530651283238787248799998428665262438139060371164707058891097786075579548284931492605959422583283536824705686768602371326640680507827652238893245149803227339603900250894039851345456137383853747273061398445981694866036771456746236710685227368242885123785207605616123840728947791351466304472233199868696942777716709810447515011622803063337108733288484264934776445766897227773649746981105578170727170429630226544795157509202162357325660813091513455868172583840312349891131880435491992449435108427623287021888888783608823687838167472111143159948093038329497079372825937771890324426208226188481729145094168147679592576555283842776489577438334224801205285700596928996161095140005290484567295471520718682392898852985609940237823986348784532024684686177867367694503098375117283940688307080223307728874039942628523414831232854740574255819779312318525023862968072584401868401126677681146356489488085288754576901449598002224708188866723059353421449893513070185242728833101003113495967429180522888171213106256924753468827239226919671343726026307901858335098444360059232050191187688851825422108403881400241956435873394654991698952360461941763195136591910397646704375702983578283496257524525280900936360670228626206178803418499491680024478664784487315624086874916365179900140455792892115295278608591576025523625141175682255598234927511256578672670906512301302385224000611725767444992376510384953684911854594409714840551840954405707532888470378393080227912835821188204171353256619242429075732983108249088409628817839433782229972582866154298231171430198678845716910271075617082080636876320640216371460786625035326725518247144846228780876377437274619082130056170424148662313417512674285849757489137187392147255118642939683823085)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1034939616672985752487188203836925731218169834485837272133625904885276986074445101323643887642,199440400275350320396152064530739891446458616052890202123183409775181093528708155300749340,122772797772347293556174654478295859614866054213815398247746806904497487577223699586824086907326144542,297766625527204495851613866249605357602,3248500954916242623680628400164,70273907754914997984717948100322278282005741577170927386054180692579992278024149232808978899278077989,1329339798989843628035320783383926162448433753441337453268129868993811354077782913608149267494617808054727526215156143792455893668618444753444904,300365769800692233538918493205162092809378692208361070618936961225088246587441,26611640622318853075550610796060722,8141604117560938647612656664960098464539896412902682370100,40891843652660117640569063149838389,3644649027093734715106347229239,34401432941222511394496344577286201,38182514128556320928445566487734533812219626925508721674472880092656695321126210399639634138850003658760798707788,993848156205877428237341806108847068824440280237318253,82977532836717522870934674287728873787758136489907260109788444026349769284411040558215547055055273565261760929904,8478221253777267287625459809637401736168577604065457834092309575112928408982492516218458041589873,3644632099622890358545768161394,6794643822901210604017594118098074118409603207342765210677128147771520,40242806535669791144319127806845057,8478221253777267495146594739640020721849702299323317689874610218065626773447881355400270068162691,8478221260740521350193210153712384430092470903500415810619040987220972273636177810222072916451460,194748527886597060954438363504550474099199276327230,38944762031595994302880543442182463,40242836246231324793729620228186502,69453588510943373013025154173882556119261409116221585390167150948055918766106378393542292328778146183,74556796699004270321168920005789641484371510898768049558159059273190887030494056654985441446037120217429863145864,1341088528850547181654914001239261407021875733021860235,225985959668106341627312955155345449357,70273907754918976570609226393459521339990916143891731035260559474319515989839294508785079166282342798,1400961865891750084465633453931906459156453945992716690,11683430591026969020501050007921044,297767842471780715394615212848554451349,69453588510943373013025154173882556119261409116221585389765737534482367549558735464634621821670498769,4668488158147700102437700626376451940911332538426740975037423745751909651064145901695779116735864654678345167747522638525510537778466166268445310327656500273663]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1578894679745743665309366509397767305905546217946065884068449735585739525219295632061310902265715552627256216697139084127934883059545473493328706624837693749302918212617001459465005773116321535747070135616231950669915397984971847735497179201065355629741831790128801745604324210880016925833816382097465428173667908897851631324498689321446016980815614259868940231035623094768024173561082553974029556657515913954307387351418385413433980354770075144293049495201089336406569577808951332247130141473771432480785804203845117916744451243572736830129464736674147348777195612755978492490581554470415857051558874589920865008095024549674384540557469152657985467566212721096674580747942722649250211270700204677643535198560565632815428760795718638292943225339394676760436513636037674395917413003672497459326842805167193684450428313009990021435482403424998789357173972523386886057493934911440031163995764928981374477427350086371654250110697019808808559110522724888237819477264686310016695145812430834550560252622665833179621189799579116952523221355997710521888433575442887856617599996860538286327435549127605121941064621396629861490821502894000077262064762539019077537701564693308806326181066479648662334087297006027171775287899956702540621120756387881238873837913188908835339394712100972050968649777705778737665959241992572321358554337545178842407779668386485214716084010433850431959672284266345762585965043800826208227349296908277320463632427518903718872897969144707317879993135941684783343226623671068852753309470015230155117546319085009828784607634834744304153786234703817161296734036088988678720423029792914384589170504344352205186524125805613654003118910706141056384403875677868593521404407555880601760627749196487238747855933183276904012691738385307392930221704847748787107725422785084100238723806512545672723362998641716225632745767147085053061000751301742096919735007601543549246848337124566078784557591218105262601539219987145370757842838805526322199057330360819893947306990851796339158516372145362734037230416500417095181849130661073069122408830725828420071278104870890175499761426664638628213272043146838423193505580360121184096334316514826739627677225652170804120486519456828802157089414716203767202954086366263760427261665655250898460183425415053913095946759516930954774908672479205235592620617436436666065927189543422165517688131018156737004018423107682232528888914807504806216561613443191431224195457165694089010896773086714444897725503452545114319415568455002417993385180275498815028463036634672933444680928697105265667649660105896890739632051229376952030259408267728811650284195954205294383741322082864793385849164791897292831275013715995297891604311200796248029101199913770469761896612643764214855218375564326342452233664426891343538057175836324939865778531092880448189324225195544655717659871146142163195249911188841479686376332966346830631860224229533191273337057602349919382611743874857469703960427660)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [8478221253777267213504047140366522963777027480007517747703344528475125589727926264238486283461174,8478221260242591014895220165231514041767895940066173942746130602846303158121068087266309352563255,11539956782058939915126184674531517786796598431207355751330371153717619775648971277592905464384283255230316821547147844018928571585241659,8578357880237797282440704843396570728282786210778257478482210226866181189063060329545984616014554,72151925796941501508868754015420374146062063588929148777422818004958845113279856671519868008704365822052126532315,9321347339181032652644059108332163220337408806537007211759814969146488635208536398209985892847553835968864991,281811183622982011441178769421579330272,2836892236375098085187023115315679240299248,9321347339181299708061551934579945569956455556531975780281845332556620695972503811899904155291864698129064689,9321347339181199526631240429395296862852262120260417832847843952131094352741142528633436078507992178397127410,69453588600582905108025833253527704799172940170284899512899703984730105804986266780620131046940320569,122767925149701813674780747115580201114048450456429250899371300017439747596520544875195931052239594304,1595389806252153703421801825166832420255186735115379521,14986318988000527529616722600600203326832006831536980005566851710367428757221510310275626192446277,2052652364263082177601238731893233334461255,26611551472500956390102677898502986,24345751986737099657733406314787572431733071823201199918364517740113852814638471816011,14986318988000527529616722600600203326832006831536980005615852371204043895960236253745800814895948,69453588510943373013025154173882556119261409116221585389810339027538209395119950230938343489071588173,40888090232352581692431310604208813089366461693080861183840268490343030906428302017881897157763415536081343456078,7339764534965310485278783255053599583531041297477467284019194537015946755534128245411051742182575997295108943,4991221952191477257376868970240333629073054405893659812480506640803235990649238478442495575492248466937193296,4912451969686253841373817512785,4991221952191477257376868970240333629073054405893659812480501524655475524547799859697238775851538868452041554,6770976878199772750386865984994753095131188837488245964500875580167488142493902689504829972705721395550724947,334955235183432349224397296469678596828090054189718414818019479472890109185460652124736222620053214435818338942821204,492563259969010266074347867550361539771182945214118826883366921357962668513453607910627226270582863301713052529959765,492563259969010266074347867550361539771182945214118830175179505022504247961162954071498817537315696065764175644828502,334955235183432349224397296469678596828090054189718414818019479472890109185460652124736222614007257100114291943646039,492563259969010266073513469094459052977900527098708110572983734120747137689222261809637449464079290835433243046683480,492563259969010266074347965331569787927840273178693923560340466176187950463360562346372908603673142969881825867047769,40888090232352581692431310604208813089366461693080861183840268490343030906428302180190701259954751051290401416026,60127351070435823495301937145319708610942913032393682424674164879451876905422500045191088012326034769021759497051,4991221952191477257376868970240333629073054405893659812480501524566250759699370352009592673556027132247909212,4991221952191477257376868970240333629073054405893659812480501524566250759699370352009591935524110405340341085,40242836246231177039593454716756831,993848158881901505218739533760214541955515054213407584,37023169332942664421213704242633660783842239172763638366334841544400924056484845547699254775833478775291029764772730692019042,1508705228632775590832511816707015457364425294203855715,5308433183386240469683058156389,609280023460873688644637325468791388813309215199621428770393882607537168560336742473579504554169537241958,1236408277864387536907269327653293714837160023779350055396056299998856646207305505726363556142484656595815,195846304571209691234776208689040940844425784271720,492563259969010266074347867550361539771182945214118826883166054102430294729010862649084580945267587927490203425547114,122767925149700321522694307527927620174568650980132583737944760732326628281589612377005022226361197436,4991683760158784831758849024901,691526884263385011609042752215977612813192,67492380614500615801414031543637578892336757655294194685514410051225179219473570284421726626236999298037644895119,122767925149700321522620191544116865653407799963950940205023731834846506947201206334802132023803749264,4529336991393796191348663338771492845977285271695072990991711122730035360868864833004347365146528525344585158621093012479]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 252813975845203542269838204465463481688270008084691941767865864699274253677469936308412664624951632321788675262293654010894988256110463616149894271268283162764545647578812341534294444184678775455736062029129341625953754124170330309417059174759309784102274861307821222862337084345811488286460743179391037822951839575372037535096894509440215807115283536361183684577925618587494251488558135350804250160026639653140248084435469997268044882439316362836220514331428416263362353675753119639280659512303531818290778767668032299835578632957394031813813909355476099778648245771299693719813933561614299144205781706332031217974979216203615188717227871999634025545172662681570528845456380249201602122198440580417054979381095553659770276992650956300159354100604290582895070580006091570099118017651098421141171505052347069757180700158177329828967623427985819013128603918764667879647482240040254476694452522168923573525245555332525045838980175133972446354754858188682535129482711206161941191574431867305636777436647239044913328638796731258797248764761350754672166844467136696707081335718571898214957959071940526945176629759848105036231079169837755367041978038223636833860671060437984817186127810408864835443202936410590192980432581160722031497844463101253833828659096347165773775284046223331790509869158257227103485496852911301814525936110247335747759897659215830384527281015088758409213384206527735716884243768954666183999547650366159275883341918229588522991544226109464762285068446677343620553376552783774904033122349423484215909790766653220116339543137461694152522501581925883953785116311835771963703551572888056423978070426002910470745621013079540404773484775195787484010488562112948180543811884249989711815334675387963903401251615986175141468811598545642039416479938180940027548962170568120656859054603371208723703383041369323753935255435851751464080397493958773260761227321375804807849530628101470466314714019571329615684840264708522256088383426929726612847269217579151168719173141420614496722011207329524019325036443585195393298061403944069785728186990580237061585849760534849033391144112414437052415281307800154304299225222003975419129055233182106400974961108113365540958281387118790800857726286647838629032677753445278890763487769616463857244001599684172498784387340485811171031373180569495230354390037608264066592025775079540500489104034789120942178607028604489429125720918050936270250207519160143678425632763746908048688436129969320020195106057812581813659472933958848403665317943315111498081660436703303242657688557249355060677193169097747015811963644705416418752799645079228879190453278111098489424459645441371300673060123994418927976401067549280438137151300819614701541167908376942383619522612033783310819164433533745941022405298527747968952951340071913820321380968741508486232382527161453210376412157396512825823903018151589724765038779260227399572234724473866063654784649756555797386639800777905767359100747485545437586631476825658431838755089258893387241739059112228687458734303959650545032019061563693698908916)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [609280023460873688645244483608168427323419916552147496180370315127772405347027608537610399476740777944115,1486422505706709907511571975740275187360827,1486422505625510940827396693403717146354748,2754040200208954791524606086945243830349717794538332875459602953877230899102921324679787286276166496459175530304444146757,281816538674301853677060103835632280646,1287211731689061386546633809990270787535718814485587015,69453588600582905108025860392519475678253540610932423111720971909361197301602915898256583676741657672,75759250501384472633430338871557758569282731788906050609921968149832747412785420801317882060540888398942617838666,8578357880238647214931389044550900055940000327664137713656171071275131195052756249185620771054668,21905774932366479032794878293681229,82973973315664321578177010807423489477757280554565082222215398273677186171670292770838757654825438377635022480462,9101171472046152681887956761905623765026842642068874366700385995145777165089284540390054089980286261895734351,1110982845708758872300775971890594363024676243416266735189305974354270095746674149932755684909904629441616,42269215117471162128214846781695057,609280023460873688645244483608168427323419916552147496180370315204010277369879163112076641416135493919828,4660955911744164781905674104134850821585592504722486004808245684061582517449750424747434617435301226397934678,38483182627592176467113230653382601406227707434711340227165074013037745768624030451253140505994704405547156874327,4697654129344748103895658160159799099497884865830329036426175689654726574256084994869198314420241858012750936,38483182627592176467113231648271915254355630285502354627308240187963884982109698814785685361150769580277705581657,38483182627592176467113231648271907837329207879340769259159694077280348218200982772337570843531061466264559002714,4660955911744632037233840598501475214783941678160973321205090555243762050439245930379666867793328729116222555,64636589532065235179622401681377689267013803830266281220044884311700102837885774017201243688135416737452573959260,4035080688742879906446992798482553451576926763890086394509009034199747251410181488658991209422823825921891371422626980957,573444107586028821276325459002976879459875767581731090916244643817474560862681558573569967814397854327902,573444107586028821276325444181588794515753461470521416067629660004473088354228033165889919199191775683679,573444107586028821276325407120883012087420863540474658368555134955751865370338762366755325284743200744544,38483182632078227770523155771900632704630449549224854193612831533840790062182178072689948044587002690450967602273,573444107586028821276325407126310987180237860374312916646738398397870651838846906726346511916866648253538,7780120749545908616576537154832486622230243947307804884050540594741289517809306350809304304482955055847285859,4697654129344748103895657978034590453667122226479597650688590186743279317113159927309431327892947260124800100,38182550829014212899744405194848457464451486773453827671146518005291851754818329668882052057469249591870570472550,573444107586028821276325407126310766270420060200954548290837380636373895901540663806104899535114128696423,522115065284854447754337649829740804003078951972227893343172522272645001868282972676278622952984442517490707420259432,4697654129345482357603314404058531327059898797476095922430301463687495773279851935572476508707744395676460137,4660955911744632037233840598501475215004851495961146679573446456261523547195183236622587109405710481635779690,4697654129892361788393939913554669212791966177471762254328560097058042839364940496741078991716230270090847340,568964344695389652982646557433356381149163657488204729993081978514883426770178749931774303161995493483629,573444107586028821276325407126310766270411832075394536162928272910089189654038939552385310185565508969582,568963797548903444863096719557894374352679616831924569941128901346561387472463212181970667722818212439151,69453588510943373620235177455144260734520289660809981847433970743841840560356556065329536866432689265,4697654129345482357603314404073357238494184635543388906544664168135574107589571877791869349833435686023308402,38483182627592176467113230156059364996441065279329092080344233912581594971276313010789163612835207393013781341299,568963797548903444863096682502616567017164015735716070520237639739958950957082085742427260440493085009012,187576633821354166653242399663239620917472349762186118559486318729908662987386535441643849348494668995934340888214189841305987069927435117685,522115065284854447754170767678500626789811044115266486493897385705382964002035893021065166022817089780955114270467190,4697654129344748103895657795901964781082615661258162065473963879015966699586985846889292698261816918944097399,334955235183432349224397296469678596828090054189718414818019479472890109185498774383655334007288095622298382863803512,281815159004974888111431009471082800250,38182514128554680323519827988614152343426951440866109413074029843749237159239901995734285482112327558346091635835,69453588600573953168116509130219339950920387359433274337955071416270981732439827818036197453348316288,43567457720965612307584063237170383,1340496007769631485000739367862828749017570294448029304424481853216387967357939632317904561360,3288105365504759702577319158994,402582038136814802204468470,281811183622982011441178789212788630797,568963797081648116696541540774572797522416196718467572935516285221670385061507283869374332985250370659604,4660951425692861331232375300034116809144264519866387993583447356609939583007536291327007035665925363325838644,69453588510943373013025154173882556097869046328460997498991231114759104098178782645822518207080146229,1069676919372557115727129191836,195846616803424530073866037025320843347672884651436,568963797081648111722702062992445899553743227522752440622979413648674265503879378468650314292517104887215,8478221253777267213504047140366522961165655069392211608763578016938367199483681570676421616051644,44045416305794837118106820575320496252648040369197162542745321020983570601760014872680158502735597809361304311188859031496125,6770976878199772750391839824472535222691590387989778440729962561515504344058714315276466243694454896070862271,8478221253777267257977256989845573413775884354006883585109756991742255003989631670741550764238272,8032705809558558070325701127546305,69453588510943374470100933900340061974825155123774332805051119210110963432032211887982237559828882920,2582562669242246017992767704429421309868473659522979405879725328993656692070442037276353646873067626721635705327192221183]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 59785453252053998078391220799516229110342460989352701219671450334201891180180230583845425027509084577376550090690661583108541477428687821825376364523015945237930623814278721061052679718214968809548478123412158840380426869810403413325185508231579195222845851757238539622983396896193621860729949426977439449986221929163312264830768850130529714454026812597096783183147861491213412538212432397389733493889648532116497233237851182762007228137009659850373022957154671198049236316628592777779258740152012002276195249485346665607665105447570635279262409786581934725945323487045086582192807639570453838324485770441250213860718074367148301836728160373454431991708223707684826064696625208061053468738309893508891859885622189428090385354114432074444850476740979671418280782368765058464851552618891682396574631523835477543775043344507111285474488914098284431695655631272231902894752296909435487109744190264817673038197179845347101504090952902673491808894692822005208181049038918285932997778295264823480342738386026630611273841088095108492972106401194413931000231764686271236651808966520364761572103696392362592451499997025694138826306531706604346136734696223120190534612361602880461365505805699475410745730830933711609256064551592689101418618862715258099722789875822788152477230778559472278673345516300933368073861285795023435904392815791511047010621631506157860275972190269884432780891826924218920607295371198495350156299153256636147321216750815210726214708115928374398481866689973747235967338855904099743592995052731365142764669606610889073121646609296262327625735532829322497939028723983771843155956867178203310090555605385657636816408870777920738303365439436544433197843042612569230519294570537792468951254415782778546051628648755201953559034082392389379973045947388109137395652106884927190222205419130941720661153601223764196789053167585560863580291380030712527161049223161759099972775406797511249020696204740324785903411492552751770862399439380840800702777555762866964660863857301635906736631973053139695294861666077021369831743046959822557771157357155924798195528312624475231470558592913362522817845952447467389718745585936494131318080695872128203601200110878750941696649786223536540387002070387669472392544331822611323121591783596682045448108924183517433521319302797959241218860386092506332230990516485357864956886647547913917940476618970085348589720973987026892835463926462980037688266663604275142256384114222417241762038006282251314748226590759659417866211356526543618611391394689094775402872944708530966843085930717647289759990207764281808807220366229219109324441698109760986771266816211645515852113782555407882758728197911681534120371599110777759188860904017590832744523787038453468128279246061842158623760507066946759109800301250326787538045360433232240429338256241850954909969337330663579810705751212117085954209510689808694999520580637350212497005159836828589185329780840401165012123218211122700790919771914054940425106126018632346108244817479295250549535297591292057466905261352576589898032387611648009006153849010427995681152368083014284084446079480568539066625667896096334557866043851976858845932760648561792526348512815322)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [8478221253777267213504047140366522961165655069392210627400111548097338107531031398245294397302282,312791155392479034898135253737216580111653289455757591181361916819088236030781660980195917683001778598491264009742013,40242836246231177039593453910533822,80118145535006691931097194492977898794648427372880473817438027570094936619937701452323197192223971374929136428735,27098388731364037204315770993223360,568963797081648111722702062992445899553743227522752440622979279827866861521559260981102255307535853659841,568963797081648116696602323290726331250568378035996023000062416456197029820474910102298393019102926055108,8578357880239132882154445476818629921416706207390798315365934106155444148155190975256922073179845,69453588600582906079375138748314753609392032068552833049620971237529222323509050037610239901795722950,4660951425692861331232375300034116809144264519866387993583447356609939583008023257330427194729387491514754759,4660951425692861331232375300034116809144264519866387993583447356609939583007860998053597981365995913504466632,8478221253777267495152022493823019918510182189245599935555232248596828674887230929650640996116169,76360514105272211220663076940061283386328795471417120335661040140933591311150696634809758446237824102308549600970,8478221253777267257977256106368101385194730428296293323846269128446972484504683862017882714121931,568963797548903444863096689915119529599741816523312419844933598635730019315980542334548751046605644342988,1034939117892732846716072685792870276713719519713430446316736090288342295690442611634840118989,69453588600582905229457498399558285082127447833263311393567979152218181775841120776839615124517005006,8478221261734560724157147721129014383662664263008667909177352560768314937554533069394761517999823,8478221257755974832878854583885956398488097542205018702798570821244603122409257093294494513735376,1034939118864082119644113780724812107691450007369084765022873584108346990480222017488966231761,8478221258751106987748299477023922971136011073166926057002209358739038127787931140654114088789714,8478221258750742737331007152823125572028481663371930605719887082578803412961105096100638112196307,4660951425692861331232375300034116809144264519866387993583447356609939583008023296967478780538204165505132244,4660951425692861331232375300034116809144264519866387870950876455315939420336461134159515660467541586001110741,4660951425692861331232375300034116809144264519866387993583447356476113331751352325465348206399519520882534102,75759250501384472633430338871557691873039331094777486633034603145597823929274253392352995332972499840979945236183,1137859782614892520340727591474394724736929517170327346722219611922532926557754071763566027505014772180697,65538393181151109820729576337904687284285050580580467551156742876127783545399260828330850399767384911077793965786,79967838809709166604512267734783381224896383689750341346080646689827425700094920492868547772123439376630598969052,10055266896298089159941573822968779994630298486353737264734862884117375582409934333457356960532350777310684893,9853439018090428861991809268280757943561596936694458460002330817725486094581002769913714906058348317550683870,9706655106667064285248716730981424379350616777387688468083125132004723030511339742197233718659300273611187935,9633263150955381996877170462331757597245126697734303472123522289144341498476508228338993124959776251641439968,9780047062378746573620262999631091161456106857041073464042727974865104562546171256055474312358824295580935905,9486479239532017420134077925032424033034146538427533480204316603423578434406845200622511937560728207701944034,9559871195243699708505624193682090815139636618080918476163919446283959966441676714480752531260252229671692003,568963797081648111722702062992445899553743227522752440622979369074407787348881932170469066433747008726756,4660951425692861331232375300034116809144264519866387870947885126973558646045298674093232596526928776700995301,9321347339181466561678373492335276341471279001361031239299572411266310820595486430856700561513343489314760422,9247955383469784257010539413009712727586948915637630235093338995709918350425734519311250545345750261485905639,4697654129344748103895657795901962066763691072413621677205592578496686434242621917793720728679515258336945896,1191613656427102783389572318416586238516813273575162013557350480347155083914274610377976500586193568769769,38182514079275920025455618457879484900509814946745450041725642532867491507848834716385906467485591804281102640874,620619780107341602273885283556492105200038493805859769340907227924844156774163834317872206694441311236416728712980203,76360514105272211387537064121382383568916516924197618107222891435957624697930485034431980537689289996768194438892,76360514105272211220663076940061275975635084283180613227117999584907488701871678033813659920952447595868252645101,4660951431707867745101500008157164127917630920093199177785872774976937938263519814625699874874436388927940334,4660951425692861331232375300034116809144264519866387993583447356565338092610799751770526544820699190492505839,9780047062378746573620262999631091161456106857041073464042727974865104562546171256055475345520616408826881776,568963797548903444863096689915119750509559616696670788200834616397226775253286785254790363428358163900145,9101171472046152706334875215651703984368423003816469354718449134888393374403710260538826230084023153644906226,620620080775840645785502497244208873351612477422712321281938078999372566664389926979923036408736945519512063809005299,79967838809709166604512267734783381224896383689750341346080667644472615544229030090243324192883395041923440944884,568963797081648111722702062992445899553743227522752425652086990219820436534635978623237871681650093565685,1110982845708791469352306451377766558619486230921233851409399466179937229009603622812825930945889440999159,69453588567981377546764731749924208936370336782609780039300091406092734542769727021822810154413958904,5568289090780637766386785989062377081159403233673365660056840234021319847053589967491152053761755920468286906548367763193,1034939118378414896587681512994946630985570280708483055259838703795393888045495946187664107258,9101171472046152681887956761913025411708063622407672299065045560930558556715809328436430498554839370913916667,230174237153116894563998262073344110148849561973093361051062929203802612755881430672825923182050160159858111727677868189667141372,641552095899126890594943577248921091748855014812212299011971907999030716242350771258257727090124323514882108147476221,5406898473399802287928929298807713060618126480140230468735682907605605791077076202038439160699599620981050390729893979902,689573290951022980002493758734893055057778738191117915474473978594875101517490016343176645069265429415793701886732031,2562385144524212935463177637125724080578366701926307609005998986344635072140082178594637677345002278276566746579360392960,9321351819491236688675296607299591611479433506737980072018804528967571719437218119966269987105384298103023361,1408686130622429188858176840152773166899680479983215536991359637678531077330180380725761618981257222432840633947168458309636412516098,9101175952356189843933504302383256860938110713547952452569387512757102459863822717955615802387039328667805443,38182514079275920025455618457879484900509814946745453858277057437950400379991805524267398400840532471508814112516,568963797081648111722702062992445899553743227522752425652818008658319965289032038794768188573247942534917,5084326562548886140332845207530759367783460629902393539089253799115023504553961559562445912197045030824288978475340113670,38182514079275920025455618457879484900509814946745450443435597752193361035073409490330627354614065377589692835591,75759250501384473100697874334212965703324784388211700438922526988457755235874815629237130187043314380845451683592,9633263150955381996877170462331757597245126697734303472123522289144341498476508228338993125085885838643013385,4660951425692861331232375300034116809144264519866388410422231548994608143415907302979780718130521442957240074,4660951425692861331232375300034116809144264519866387993583446260483711584830347638563382498453660622181738251,38182514079275920025455618457879484900509814946745452251339013178960437053907010482563792794107349484685353920268,10293790752360522592238494164891313278631334573407153759023354669252141390965795966523532901526067043058689805,91052789640346648619218909250911355855786843215999359876850036261171519172260098067044024527509104398,660021786303686802725699377295863410719986142595242977141992461318726186045321248860607686374114438217404368040339215,5376637732640971327893898996010802765215825240380513005706215944944283520722658065511383891470026879903807204531965634320,69453588510943373620183293551583660852367971090793765111315201311801687973833476242466341022947452689,42269304273333688019813505215670035,898207095201810431807154537801497739201112185695417286182468909152101556729268375327446874567294794704757,898207095201810431807154537801497739201112185695417286182468909179338767915504786327483894577998189406105,43384360337004588519219863333405013998314776044225539517790201065663957130277775055384078963061747223657327759822657886988231,23222153288902006251121488372288208498054082094705259670013283891980680539415638286376306961199307734803618066504534229886960,898207095201810431808308071572240576510616869950636218609218658958991011934273866306450533873227713849343]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 260196929897767625840647984055145397324742608614720224517010411427113192943011104794469041477801085513042485290229701279506597562339367315767688115530134724158965247509370814858688894337771558749396506963533736832531676984994847517999516095418707846624879378713533561030998281177897221224127061671929694370632090501244161238229296699985145624957847214761849926363897260707002072334401306344625331378970910813390287614927445271375894090005917241602518180071010056035507713312496209377679493331383417459954368158627395407269584070761572281969017299098561902170800176556128133582231647155529512441891444103752328511151080159232229064211753451457737761633419528064229036087065161370127544099639556783101034023016857380009449797240026590535817015617883679356334383800783863349128076058937044416512644379679467368980819643416745676257482310924587201833903549020232026984498507233629902834270541908897108917077338820912242825562736376701973854772645141024736368073168533770483471260647029425310324706604178350107945187930348215825889477380056227747283854292439204247167654395879376775677264150100908188976122719529720010720675222778525447448080298021479452752017764643289469620055315890556619917079050523602317893873437056541129751579357265959698271535714842776459037632420542589330558578168499719862745226345511034000192615217365273905809318868781883471861795778465015656076790392870905381936753516271645792481749587798798154747998113677578550080523743807224249038923920570439754042515017210710772409963284367534016533441012988721871153316877616895738589568590336432129334906234820611737308660120430828810908047984873781798011412524763500383704696178843789857500737957431723379563795353126917102981319579581603866450376253757147679662533262971729510671408555946117915028808724560980046144436616914131432490908156649486903660472051985123631063486167112544532478375871862762911913154970531364639517125505026795563814011246159206124887931063249881542243321232441416241067780481785103605607699850903468432515494472495482289659412046802689584111275410778262044461168038932606454167580013273822152115224684376958741454660116910828143931389358386058546230257169618329923043241891712951912759697962027709143465746889636593969348029151454679793224497047883703001058235477879039696583078533420177150346040166921741063243867667677920115526049457918727247526967191651692460879920314538877273218122164201026124443905470654280647169589704973337344523338342647496050030245004232783717332296354634427104460186568053700165189511755925008810424308701684628793192923543194706194861153063357068243448748211276735030718726935783111022142455163464962144888998957648426697962974667193182510458669239020813472297989397971642588030791644252407819072918366341571944168678106802133187190486569603065428070078820266595640733537958431120655285014419832827552521398980986495785430117606520185798784242062234056291918250928567538305932208321902277661608750010919299842693408823150778314229651733561638286364250292167652932167223024364630050763970451756673868995075573873689533019886618695882169771138088698919981096914927772429497040560423090602354101405871554442555295437)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [225985959668106341922514903530226722891,9101175952356189843931017564650987964917723083537061312817607217651539512147215634015852382085538326761285708,50056800475501626614111842854074384844239690746853979472384727081918319512258626885035245498848657238406169995346,2562385144524212935463177637125724080578366701926307811238514103464388804826717036516086019264130136566824337076599760979,38182514079275920025455618457879484900509814946745450443435600745348714288762585971477164757561689632939272415319,38182514079275920025455618457879484900509814946745449438805059994025250750623149374892368291958630822792109599172,81921826238579183167761811958475638470708707100746010844568760434396410047520069010406374905895667074603289782726,4660951425692861331232375300034116809144264519866387993583446260439110094433286392280311061908363899169778120,8478221253777267287620030951121044122017014542010615091464648168654970102559702679433685328046537,3307908780684068545184770795979,187579087833667035641632061936955975532921144838374714283629494699198792106774064632455977043217462386306706475195577196411421962599286286797,38182514079275920025455618457879484912270390762118140458985536801474127734361927714959453531431488962001025214926,38182514079275920859866298566367207686204333300743534013253804891146369738475267948898084521417791630202651126223,38182514079275920859866298566367207686204333300746825825837469432725817447821428820489351254250555681325765994960,4660951425692861331232375300034116810579881684828874567747257910336197233198234065824993881361953701419395537,568963797081648124156390086921372982033332138967688058910250977793552050976859586992372230173800320313810,315254232085235109619092227847397936761462594424655711103789604985342008867122050170344922608464303292665215209023955,38182514079275920859964079774615364343532297875840210986798623116428319645429703694580417611697459798975988214228,568963797081648111722702062992445899728989463480087227513326297291812280695536082135203924614972994333141,4660951425692861331232375300034116810579881684828874567747257910336197233198396374629096072697468910477355478,4660951425692861331233867512680710125439780340693734567516008227325862488523892520393653675955971404224113111,568963797081648111722702062992445899728989463480087227508210149531346179256917336878404283905374509181400,568963797081648111722702062992445899728989463480087227508210060306581330827409649232301988393638305049049,568963797081648111722702062992445899728989463480087227508210060306581330827409649231563956476911397480923,69453588510943373620183293551583674332341304322822687573279665621016386023831394011721306863642454492,38182514079275920859866298566367207686204333300743533812386549358772585295730006406252759206142417407353546713565,69453588510943373620183293551583674332341304322822687573279741858888408875385968477963246258358430174,69453588600573953168116509130219339942692261799421146428847345131564734230715574098446847904728590815,312791155392479034898135253742190419589429084084058353813811365265528933044737361758446402335719557280461227678607866,8478221253777267383959049196568118714427730778264082882306075474767756406236916382643243771341307,568963797081648111722702062992445899553743227522752440622979413632338053192264113615570954659829857233405,16588309264941210091412988880227367412784378514279341126035540162720745586691439505847072443181567]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2890395821934238081955449666379755834408063824425887139973080959012347898079183069569569786208135776909717559103327027717012728213632541851767636823823638704501332336153708952771914709817359855644765805708547269042435231803627725864100442707739648388284314020073033514137471131479558653893851496704067021090123869238366706620215785618491551908011628248867460604216006200467148119125664693841158080012987716451134902641611906170243775826120794780335343562149976221465814692083736815662723620486321668314820723211369797623407224060179768144386077375896958216521274265688034659432748248940010047748888362624925072790140902683999653317573466397603475382178591143820724326408538622119802760286168745777295864052214695455945566461651028610842816542909178131503965943860710430977781140487293841363123132612305208163739175086633307276704225095200965154321090979050522224592915102971140120274523934786391509708575607766301122117158055925375124607073597604957372594958469012698419321733071534414239418367628314854670044687439928798493023190527168638502256449341156298933958233593548604494324297196029706430023191444969231932441692287506960978209541715316048856872850930343659887313576183550792111880096243297968192065661954092480073173889373404315596784812068903641755080494803492462000221620245547615230161631241571488087059855801052093148560079119718716224805929648240397460377993522747947587808756535927574344238269972233949216348271757531668274962002625897633063160166863267126938141616041490914238384485600632048401245279730526992928031083397358493823623744527827356775332857953297606220166904280028968649841844680379325787336617770309661799365125557648337315009929839570632114197910818928310885803419467098487391981538237486740371167324106193721054096515901795902000816327188987230886588003873464040384856388646090172119415235115092693189031382779601247183853835918157365387526236752133763683124241393759445166458304986104844507748638963569577860141992850010027864301326933703280629155420489661405854164095674400789887024158911436550853018738107442226169910059568927993648446872298220960590571471099113034382780180626912291872506490205873141486444341659546804325629667747678767286495800388488439920544750280208087546579359671539938999536304518742525888016759274571040365532948778233245685590253853100201844556435847195589181062274422808808622917547310070256137167180567081521091522979097897129634041801218192766298471856017105941866364367365444573210521813157700351021277369747796540029184770926282132122965971105078763519182690362289076433651772878785072118915052179120148842853079888582113722885137719565945481047236569211366756586034700745604923190603154294272590819879346073739577775716569962890825477477436598498675034504731866535630767983491972310502028799828890660633100053848368177792782414179002811070675634733125668620269062167631764224636999931986240667436883844028952800766999121175639856623622403780149080640505966491039942935818920827734)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [38182514079275920859866298069043971271894231213937713010070436372019403023373558784058164218884996577667164776980,568963797081648111722702062992445899553743227522752440622979369030847655644051827123975345900979193227811,8478221264719350075083031507089307348005390564167395317852704244184840565332671149357990571780724,15577653234929713199536579652266616,25802753655906396460923002744905244538250639789734874499669894520737251611960622033535,38182514079275920025455618457879484900509814946745453858178935815871525420266928350530844623759050951542293244556,38483182627596004589929172087745329348551784022855182341505836492587319525934478942588060612499703106553986001549,38483182627596004589929174574483054185042193066719510290018196378976968297857141081919858283757270296531237448334,573444107586085860275020115347424556571856316549237706654009991680548064148807920009263417398066113784464,69453588567983864284600728646001076340076787880565878911380276229327641314321023840448247187500018326,568963797081648111722823509453649943700886890051403529081159861000705816897297696067429516949372883020440,8807608129509460633406830142030169798550556230101209617432605340608917078190139990911154076062262584552827546,38483182627596004523163280927406028111341717215703419635798085863701942782994535160529678601772054232392643226267,38182514079275920025455618457879484912270390762118140458985536801474127734361927714959449904654156232097207003810,9321351819491236721267872228703243846869404717973245754770128757319306655341181039668449758214231917854829220,8478221253777267213510379962147179452601000900514341399452346366740639597129376374427902483213116,75759287204082110081225875592272966453246102231418421155192229513220259002812127025899267190085997472754381728573,312791155392479034898135253737216580111653289124419818664887321562973252731534479417154605738111842899903203615288132,27098557110553226147544162929945413,568963797548903444864068016941491984074800725288931725703857058493924836539476024266286364139626329910141,8478221260739914251305006807386896289914716780166630093472684966134650600690878614516873002331047,171958756250110309025239813670609377929457059534231790170740715029693842109373524604452419710852809067763948161760217374490995624,34401264526974030852446775298763690,379282492154376138338211245102833973927128782091463778091467102127035726693342241378497399048063688494697113907735467,27586176717297989831714265102953389,656327848222774820299548217286474946925759917038636841516872063591831118998580998313217626703344443071070868787538863,16855218002912485813953327945287358222480749287744122476690139432924032927823830414066474238978993,312791155337428336848532426406948740304976404043738758006603919993685437770816445157685762046083642040398887241493427,299846810304397763133057979,30507051717676777895601103960845244,69453588510943374591517739664448128907294336539910412150481817324356214311676058739775607167332232125,1400961865891750084465633453931906457913357092866272190,69453588567981377546690617575806749230808911475714553954628952301890735314547816486178021542836939711,8478221260242591014895220165231514041767895940066173942746130602846303158121068087266309352565697,9761699073450826001527376432468674465929734337127727215061815135003894447425737746871713407432597772716583875,100895417901870202278895169272940719404683505514036794932164653973525751980738838416035294479409851333,69453588510943373013025154174434736280088691403745706196867095483759760733175458617481493085696404423,44866987882458292791203556962347976,1419778842146258639355946394718886483362724167695911790738210990244458265581945312364369303855270843063605725778944440926515090271184,4660951425692861331232375300034116809144264519866388214277775037416713744460245225207191367390423376684231633,38182514079275920025455618457879484900509814946745452251363533107248559038048629016925477219406918861602378853330,661253098997324130201083097298992898651394884447445022345946054701153577128099376563964860217566781209180234529745875,15578148459308954308956952320289748,1137859782614925112916348943251774136390468747027764116281529945933383273103936826545540144254867331984345,72151925796941501508868750534036080141933425982466221632579189482356413598307161874265768230367081342447827135450,411296622188946652698187936663706848575432049026245217737169567737668309872202855863085418512391341067004075680312288,568963797081648111722702062992445899728989463480087227508210149531346179256897523791966028111716722781155,1408686130622429188858176840152773166899680479983215648168050887401855802238910242666893397595896648953475895514849644368001484565480,127620736111928142815987862678451530730,70273907754914997984717939052960973258260482684224616150271424209240026866414965761139639654593702893,8478221253777267287620030951121052350142574554138524199190932874902471826813422268783233947773935,824295518709942892858151784403361376904884804391467250428585799520937499209331489170319958725524470213616,41650924450224343785016869897742042968528220382499954213957039784318250862569538717696737303322405227928351954273616313560052,3105681168618019096021921410946581559421670066513165723320140805396564382587618513928456752042530304873954547445481435277909360225269,4660951425692861371978068302025300357303808729753643692223750633292514167398061393844493420855672352415001594,69453588510943373013032568487642564656664748118770148588277904919441852252270783971267979047514254331,69453588567981377546764731750145118754170510140978135940317852902848671849012647263435191906933517308,2308629782568823608051042810886903964118014,1600855086957507625270487288325249211411455]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 32053849162030384436756946082828489572444804825758223668891043098597228236862458203006033632300712979314463522504883522940016304878077492505523088633645099608091348726876357436078427692783443083096569265019245173092501512407258433016992506236781728746878608485350829273662077640142582447159939486617162247478596784193023168756746601409010859577518926754318702983898495711233647037146518862037729296010448031327839595610552704956525485171253341482416289523494799751860865174818638888232137524316131767058029929740136702906689372436374037817063807540729312737702285606282752499276083879037447879790024387887595291680967782232021836366826325326121698136655598337691939951476466874417965743885168678190993204697990126361831778447445883163567554630962664049923235679070501063944981267370600719977607097516382717296389936551264478107361080412848869317465274335290592003721840748871283456663974014533522605690495984380158853985221559051096728170980062371517814801943118937442714119027120092219850761555496086068312460817897270986586449768447326803869383110967422321469545114989573233295582487457717442957327179327161866289772510933790853639611299611864635215455671881530648076276703594522561598140535358466033937281060547991845610812263750597604292589224436877009551172219411758638231819042966660579498833265914642115594802042437043930672563231429567202015642414690098605497842631760722525573662123559451939548350540127488789449852718731865950107855889423326065971730697938504791556229046418311436350190718362459251684159755053519496547174614650387233893828915754416936705063476137272861147320291678982959646520615549569136166854524730932256693344930061892129236284864300389313898371951338657981491141595943291899829616589104705919900024620336486318218586274613015579521221465162568288741288894686206604569895377514943279404796913363390161439537833237072351102065308518753839544359214268596696223906829910933142859412186950366964510507077237255781490536303583832545224084068264281380887705811231964374727986135143304477086257409115001637775942072530591993546226703324169197341094546866171674971890260860686989072827765072035985701294701642495419868953042579679725916665991259564321797837338949422009960898684129305470146283952643875874684299429959185827566359489279594978486950960878592468619364842296248940790817329396071143606751355405286298894504323143236900736512997554987767249750165957342012127333470705546340270072811362921745902981780265441172442178033972410371068267094487814713716171757114648175903003795180973321260265631866485394967831170715677245850398036136421455502005683719686836807710987595253706011137688215347629730607315590118138592696586159281664431669141070713750913601151272566534567620631694319099857549899942005375460922797119708014955937796741048594006160193876659379374953803379860972612652680570908688157487159452778029043604019236495233532187310687640042059650707987148436922942212550414272575743917172695263559595478564809571161317993293341688056845165153264444663077734767129266519739309297458436063956488619039996215604386366208793452792881843700409163549080195036933530637731749432555495965433408369031442503219752486105308936589541438)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1034939117892732814148443254439272822751207853459459415545176976320528676152734575007486815595,1034939119228332536936437981522211215220859802364536047345149744343061817306266570964942826923,69453588510943373013039979181353752893171856661810704614380514199790005851861327049575518821993786879]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 633066902773274753293557455112680204361984626791020083005123682810937687202288122963134292196174373956733096768567619176434234860942130670109468518591869287930253909912512144773143754200483748221737391254495085716022299947984632860404948079892040546445446965087081967694398912355988064548141715349361322792815637172290904186865679985670518003769937820023859005542061196383858374095051665911252030566950973858540826900753888761462650816850231017315313017348471269669829775236394831960883978160844381172114855649112239002551437433013506804785567168019347430889135826452621272657869842709786318770003564179911294397540538972517368785796849048421246475667715826317406397574735981099422632092953603454127146402353793085321377130244704282216377751783957531611178334155685091916400337542816801478639840349421434666884963521988298257830407317892300567502013092771290218673417144200047874180108482624181358995287319060250734412006525812950876771678723665844529345637798088876706802614675967489707679025718829772892753826658541000726662129375390256516856478597286253429512877387374999045598368066156550680604228385447018629101821323389117931796085619163373489574493614109215118165993928916377840958914298491118345388011713186414499028166904425102898731972755401210989190926427138166512092297007177735631425089262943384064617187404092630987929546308772521805120682413764887862401385999379917300033925784465757794455446570456957760571267395432484956612837760986923044398199651942378606915381056857140058388237740094951862104840767562438289298620737215194354298783784273685375092090360069377812841326332269473174366472636189883712887382560221348536664864795557953239512324971244027791857977425053758841739991868917963491643603000116127129596688272710354058448616754230451936262773942103692200387231908753496185289989705050238802863616631792098256735115725660193184434593316051027820517573871210691164817788083385497413281367899119602942701601819490445313773421807424019354855405148067696628179999758330096044578028123427548782771571787722168182995439383165881573835346515131574813807549929312817264444582730354949491813253097746615207746558831863188853322303472548040237484495099297358141133337772209568921648536787620445738494235237486962891807282685779424650846565482074476174760769452605287640201113740797847508551338592777824997267233883842552557701653920642106914282980502774130125088494359065995178193463185220256273703050560322873480298807692238212481605177847939106795563997210867559986609677850090680095526375413117142099925901433376251978394717376040711440177341541847507674568643731743214118833810455986068538707055549819659073819113884315950347933712995994882854862926327090557981954614194553314694967136843934142044249649969235815164645123551652906792647957690944971934574178266584668310800591182)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [126335341539640236102104889457919045704091415843251505901437541205072113664079649229090336]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 33 s15 11776 (Replay.Compact.unpack 33 11776 2875727104749301073793830243509373333890275542308250073547575625067456734238376474313212388248695649230052873287873605566939802688718743993349497560268564583514574037779601862637)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634398010165652184312836072891751577973481102567676546646024 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 11808
  rw [show get s16 11808 = 32566525367594646634398010165652184312836072891751577973481102567676546646024 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634398010165652184312836072891751577973481102567676546646024)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = false)
    (b36 : f 36 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634398010165652184312836072891751577973481102567676546646024 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634398010165652184312836072891751577973481102567676546646024 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=64 ∨ z.val=73 ∨ z.val=77 ∨ z.val=99 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b38,b49,b61,b62,b63,b65,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have b32 : total t p u 32 = false := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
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
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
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
    exact eq.mpr (j9.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j8.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b36 b38 b49 b61 b62 b63 b65 b76 b77 b84 b86 b91 b112 b113 b125 b127

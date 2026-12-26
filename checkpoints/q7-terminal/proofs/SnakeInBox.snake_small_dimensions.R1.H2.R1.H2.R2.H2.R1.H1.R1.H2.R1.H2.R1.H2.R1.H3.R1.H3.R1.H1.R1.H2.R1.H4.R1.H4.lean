import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72020360470531) (leaf 72022507954179))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4342021))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12645390409731) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 4342023)))) (.fork (.fork (leaf 4374791) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (leaf 40134925950983))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (.fork (leaf 40134926082057) (leaf 48933166587913)) (.fork (leaf 57729259741193) (leaf 24740152582149))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 43431850270727) (.fork (leaf 43433863553039) (leaf 43433863536647))) (.fork (.fork (leaf 61028197326863) (leaf 79716807745551)) (.fork (leaf 79716807745545) (leaf 673463561658670717739598970888)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4309265))) (.fork (.fork (leaf 4342033) (leaf 29139004497941)) (.fork (leaf 29138736029701) (leaf 46732801155093))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46732801122309) (.fork (leaf 31339638366229) (leaf 64327134912533))) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959))) (.fork (.fork (leaf 48934106112023) (leaf 4210967)) (.fork (leaf 4342039) (leaf 693292364427837485998026162184))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580))) (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 53332286906393) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4342041))) (.fork (.fork (leaf 4374809) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292891) (.fork (leaf 52228882915351) (leaf 53328528793625))) (.fork (leaf 53328528777241) (.fork (leaf 35736342700049) (leaf 53328528744465)))) (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 70925010083873))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 29140078338053) (leaf 30239724216359))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 30239724199943) (leaf 34638307647527)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))) (.fork (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (leaf 4276521))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358441) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95110776053773)))) (.fork (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95115071070253))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95111849811981))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071037453) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 26941189365801))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605737) (leaf 26941055115281))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 31339772813363)))) (.fork (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4227381)) (.fork (leaf 4243765) (leaf 4358453))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374837) (.fork (leaf 34638307680279) (leaf 30239992635415))) (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835412069279418597398) (leaf 767577832769376733023948816406)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4358455) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 35737953558553) (leaf 31339772715033))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 31339638497305))) (.fork (leaf 35737953443865) (.fork (leaf 34638576115739) (leaf 67624193450011)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (.fork (leaf 35738356244535) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 787387293610801321311109234718))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 787387293610801321311109300254) (.fork (leaf 4211007) (leaf 4260159))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4358465)) (.fork (leaf 4399639) (leaf 54430456635395))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 46734143692805))) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 4243781) (leaf 47834058006599)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (.fork (leaf 44535523123271) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (leaf 4342089)))) (.fork (.fork (leaf 4391241) (.fork (leaf 817101480593356629586108497930) (leaf 4292939))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (leaf 53332689952847))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69826438225999) (.fork (leaf 4211023) (leaf 4309327))) (.fork (leaf 53331750412361) (.fork (leaf 53331750412305) (leaf 53331750363153)))) (.fork (.fork (leaf 841863304062557166928214392852) (.fork (leaf 4243797) (leaf 4342101))) (.fork (.fork (leaf 53332690018391) (leaf 53332287348809)) (.fork (leaf 53332287348761) (leaf 48934106505241))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332287332425) (.fork (leaf 53332287332377) (leaf 48933972287513))) (.fork (leaf 53332287234073) (.fork (leaf 52233044189211) (leaf 68725987057755)))) (.fork (.fork (leaf 68725987057749) (.fork (leaf 68725987057693) (leaf 70926889394269))) (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 53332690001951) (leaf 53332689936415))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)))) (.fork (.fork (leaf 4227425) (.fork (leaf 4292961) (leaf 4325729))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (leaf 876496006111077417330701516834))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4211043) (.fork (leaf 4276579) (leaf 4358499))) (.fork (.fork (leaf 57731139264581) (leaf 57731273269289)) (.fork (leaf 57731139051561) (leaf 62129453998121)))) (.fork (.fork (leaf 61030076637231) (.fork (leaf 61029808201775) (leaf 906244044492249402425136169006))) (.fork (.fork (leaf 4211055) (leaf 4334095)) (.fork (leaf 65428660183091) (leaf 68727329415221))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 926053502972490749277473914966))) (.fork (leaf 4211063) (.fork (leaf 4301323) (leaf 137997233135739)))) (.fork (.fork (leaf 137997098901619) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 940910596906454227163330347068)) (.fork (leaf 4268551) (leaf 4358525))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391293) (.fork (leaf 4235779) (leaf 70927023841377))) (.fork (.fork (leaf 70926889394241) (leaf 70926084087873)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4571523) (leaf 77524764762243))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 108311090339971) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 92918464454789) (leaf 970605443289509498214958530568))) (.fork (.fork (leaf 4424073) (leaf 4456841)) (.fork (leaf 85221614641283) (leaf 85221748859011))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 4456847))) (.fork (.fork (leaf 4489615) (leaf 4571535)) (.fork (leaf 88520417992841) (leaf 114909770817679))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 88520417992721) (.fork (leaf 114909770817673) (leaf 88520417943569))) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 87421711769627) (leaf 120407060602907))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (leaf 4522395))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571547) (.fork (leaf 103914654638235) (leaf 121506840682651))) (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 106113677910161))) (.fork (.fork (leaf 106113677893777) (leaf 1030033819615609698666218192928)) (.fork (leaf 4538785) (leaf 124805778268291))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124806046703747) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 100617059377319)) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 101717107876007)) (.fork (leaf 105015642808487) (leaf 4407719))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456871) (.fork (leaf 4571559) (leaf 128104447402121))) (.fork (leaf 128105521160329) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4473257) (leaf 4571561))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 97318390292525))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 130303739125805)))) (.fork (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 130303739076653))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4440493) (leaf 96218744414351)))) (.fork (.fork (leaf 105015105871919) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 4407727) (leaf 4489647))) (.fork (.fork (leaf 4506031) (leaf 97318524526761)) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905640845493) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174))) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))) (.fork (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 4407735) (leaf 106115288719541))) (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 136901614297257) (leaf 106115288703145))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 136901614280873) (leaf 136902151184553))) (.fork (leaf 105015911211163) (.fork (leaf 106115557187757) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 140200551833775) (.fork (leaf 141304358510783) (leaf 106115557171361)))) (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124808194449539)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 1119166712108022117865006071876) (leaf 121510330736837))) (.fork (.fork (leaf 4473285) (leaf 120410416455883)) (.fork (leaf 1134023806189564056888371396682) (leaf 4407755))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4538827))) (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883411369896696709196)))) (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 4424141) (leaf 4440525))) (.fork (.fork (leaf 131405532717199) (leaf 1143928535577249675705230409806)) (.fork (leaf 132507191877839) (leaf 4407759))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 132505178595473))) (.fork (.fork (leaf 132505178579089) (leaf 119311441764563)) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)))) (.fork (.fork (leaf 136905641107669) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902))) (.fork (.fork (leaf 4473303) (leaf 136903762043093)) (.fork (leaf 122610379350171) (leaf 121510733373595))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 121510733455565))) (.fork (leaf 121510330736797) (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)))) (.fork (.fork (leaf 140202699612375) (.fork (leaf 140202699579599) (leaf 4563499))) (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136904835915945)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136904835899561))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 141303956250857) (leaf 131407411962059))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138004481728715) (.fork (leaf 132507057873069) (leaf 132507057823917))) (.fork (leaf 132507057627309) (.fork (leaf 140203907735787) (leaf 132507192090799)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (.fork (leaf 132507191861423) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 140203773255855))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304358904047) (.fork (leaf 132507192107241) (leaf 141303419363561))) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))) (.fork (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017))) (.fork (leaf 138005018599603) (.fork (leaf 136905641320661) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 140204444672243) (leaf 136905775538391))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (leaf 136905775308983))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204310192311) (.fork (leaf 136905641238713) (leaf 136904835801273))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4497955))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 140204578857083) (leaf 140204578791643))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578791611) (.fork (leaf 140204578791547) (leaf 140204578660475))) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 140204310388927)))) (.fork (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411))) (.fork (.fork (leaf 4489727) (leaf 4522495)) (.fork (leaf 141304358969585) (leaf 141304358969537))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304358904001) (.fork (leaf 141303956250817) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1171471) (leaf 1237015)))) (.fork (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1384489) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1564735))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1695823)))) (.fork (.fork (leaf 1712209) (.fork (leaf 1777753) (leaf 1810525))) (.fork (.fork (leaf 1826911) (leaf 1908841)) (.fork (leaf 1925227) (leaf 1957999))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1974385) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (leaf 96216998600721)))) (.fork (.fork (leaf 99515533533201) (.fork (leaf 118207231483921) (leaf 137998441078801))) (.fork (.fork (leaf 99517815234611) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 11275427880))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 42 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 24 25 (by decide)),(jointC h 4 0 11 0 (by decide))⟩,⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 1 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11678081070) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10201751576)))) (.fork (.fork (leaf 11275493416) (.fork (leaf 11678146606) (leaf 12215017526))) (.fork (.fork (leaf 12886106176) (leaf 13691412556)) (.fork (leaf 14228283476) (leaf 14362501206))))) :=
  ⟨⟨⟨(jointC h 4 1 22 0 (by decide)),⟨(jointC h 4 0 37 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩⟩,⟨(jointC h 4 0 59 0 (by decide)),⟨(jointC h 4 1 59 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 19 0 (by decide)),⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 37 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 92369177608216) (.fork (leaf 95667712540696) (leaf 100065759117336)))) (.fork (.fork (leaf 105563317338136) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 136349643374616) (leaf 11275624488))))) :=
  ⟨⟨⟨(jointC h 8 1 59 0 (by decide)),⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩⟩,⟨(jointC h 11 0 19 0 (by decide)),⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 31 0 (by decide)),⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩⟩,⟨⟨(jointC h 11 0 37 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩,⟨(jointC h 11 0 59 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11678277678) (.fork (leaf 12215148598) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 95668786282536) (.fork (leaf 100066832859176) (leaf 105564391079976))) (.fork (.fork (leaf 13087604776) (leaf 112161460944936)) (.fork (leaf 113260972589096) (leaf 116559507521576))))) :=
  ⟨⟨⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 1 26 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩⟩,⟨(jointC h 16 1 37 0 (by decide)),⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 22 0 (by decide)),⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 37 0 (by decide))⟩,⟨(jointC h 19 0 38 0 (by decide)),(jointC h 19 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117659019165736) (.fork (leaf 136350717116456) (leaf 100067235512366))) (.fork (.fork (leaf 105564793733166) (leaf 13087653934)) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (leaf 117659421818926) (.fork (leaf 136351119769646) (leaf 105565330604086))) (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 136351656640566) (leaf 112163071557696))))) :=
  ⟨⟨⟨(jointC h 19 0 42 0 (by decide)),⟨(jointC h 19 0 59 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 42 0 (by decide)),⟨(jointC h 22 0 59 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 37 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 59 0 (by decide)),(jointC h 31 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113262583201856) (.fork (leaf 136352327729216) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 14227767363)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 113263388508236) (leaf 117661435084876))) (.fork (.fork (leaf 136353133035596) (leaf 136353267253326)) (.fork (leaf 136353669906516) (leaf 2236427))))) :=
  ⟨⟨⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 59 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩⟩,⟨(jointC h 32 1 37 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 59 0 (by decide)),⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 59 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 41 0 59 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2433035))) (.fork (.fork (leaf 2433163) (leaf 2531339)) (.fork (leaf 2629643) (leaf 2629771)))) (.fork (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2891787))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3530891) (leaf 3678219))))) :=
  ⟨⟨⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 7 1 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3678347) (.fork (leaf 4071435) (leaf 4071563))) (.fork (leaf 2302099) (.fork (leaf 2433171) (leaf 2531475)))) (.fork (.fork (leaf 2629779) (.fork (leaf 3596435) (leaf 3678355))) (.fork (.fork (leaf 3842195) (leaf 4071571)) (.fork (leaf 19932577816) (leaf 20335231000))))) :=
  ⟨⟨⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩,⟨(endpointC h 8 1 11 0 (by decide)),⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 31 0 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 11 0 19 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543190552) (.fork (leaf 22482714648) (leaf 26911899672))) (.fork (.fork (leaf 28522512408) (leaf 28925165592)) (.fork (leaf 29462036504) (leaf 30133125144)))) (.fork (.fork (leaf 30938431512) (.fork (leaf 33354350616) (leaf 2236451))) (.fork (.fork (leaf 2236579) (leaf 2301987)) (.fork (leaf 2433059) (leaf 2433187))))) :=
  ⟨⟨⟨(endpointC h 11 0 31 0 (by decide)),⟨(endpointC h 11 0 38 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 19 1 (by decide)),(endpointC h 11 0 22 1 (by decide))⟩,⟨(endpointC h 11 0 26 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 37 1 (by decide)),⟨(endpointC h 11 0 55 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795))) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 2891811)))) (.fork (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3530915))) (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776675) (leaf 4071459))))) :=
  ⟨⟨⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩,⟨(endpointC h 16 0 35 0 (by decide)),⟨(endpointC h 16 1 35 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 7 1 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4071587) (.fork (leaf 18322096168) (leaf 19932708904))) (.fork (leaf 20335362088) (.fork (leaf 21543321640) (leaf 22080192552)))) (.fork (.fork (leaf 22885498920) (.fork (leaf 23690805288) (leaf 26912030760))) (.fork (.fork (leaf 30133256232) (leaf 33354481704)) (.fork (leaf 33891352616) (leaf 18322145326))))) :=
  ⟨⟨⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 19 0 (by decide))⟩⟩,⟨(endpointC h 19 0 22 0 (by decide)),⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 41 0 (by decide)),⟨(endpointC h 19 0 47 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩,⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 23690854446))) (.fork (leaf 26912079918) (.fork (leaf 30133305390) (leaf 33354530862)))) (.fork (.fork (leaf 18322210870) (.fork (leaf 19932823606) (leaf 21543436342))) (.fork (.fork (leaf 22080307254) (leaf 26912145462)) (.fork (leaf 33354596406) (leaf 18322292800))))) :=
  ⟨⟨⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩⟩,⟨(endpointC h 22 0 7 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 7 0 (by decide)),⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19932905536) (.fork (leaf 21543518272) (leaf 22080389184))) (.fork (.fork (leaf 26912227392) (leaf 30133452864)) (.fork (leaf 33354678336) (leaf 2236483)))) (.fork (.fork (leaf 2236611) (.fork (leaf 2302019) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2531395)) (.fork (leaf 2629699) (leaf 2629827))))) :=
  ⟨⟨⟨(endpointC h 31 0 19 0 (by decide)),⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 7 0 (by decide)),⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2695235) (.fork (leaf 2695363) (leaf 2744387))) (.fork (leaf 2891843) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (leaf 3530947) (.fork (leaf 3678275) (leaf 3678403))) (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (leaf 18322391116))))) :=
  ⟨⟨⟨(endpointC h 32 0 35 0 (by decide)),⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩⟩,⟨(endpointC h 32 0 47 0 (by decide)),⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859262028) (.fork (leaf 19933003852) (leaf 20335657036))) (.fork (.fork (leaf 20738310220) (leaf 21543616588)) (.fork (leaf 23691100236) (leaf 26912325708)))) (.fork (.fork (leaf 28522938444) (.fork (leaf 28925591628) (leaf 29462462540))) (.fork (.fork (leaf 30133551180) (leaf 33354776652)) (.fork (leaf 33891647564) (leaf 34294300748))))) :=
  ⟨⟨⟨(endpointC h 37 0 11 0 (by decide)),⟨(endpointC h 37 0 19 0 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩,⟨(endpointC h 37 0 47 0 (by decide)),(endpointC h 37 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 19 1 (by decide)),⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 26 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 31 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩,⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 62 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322407502) (.fork (leaf 19933020238) (leaf 21543632974))) (.fork (leaf 22080503886) (.fork (leaf 28925608014) (leaf 33354793038)))) (.fork (.fork (leaf 19933069396) (.fork (leaf 21543682132) (leaf 25570213972))) (.fork (.fork (leaf 26912391252) (leaf 33354842196)) (.fork (leaf 18322473046) (leaf 19933085782))))) :=
  ⟨⟨⟨(endpointC h 38 0 7 0 (by decide)),⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩,⟨(endpointC h 38 0 35 0 (by decide)),⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 19 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354858582) (.fork (leaf 18322751608) (leaf 18859622520))) (.fork (.fork (leaf 19933364344) (leaf 21543977080)) (.fork (leaf 22080847992) (leaf 22886154360)))) (.fork (.fork (leaf 23691460728) (.fork (leaf 26912686200) (leaf 28523298936))) (.fork (.fork (leaf 28925952120) (leaf 30133911672)) (.fork (leaf 30939218040) (leaf 33355137144))))) :=
  ⟨⟨⟨(endpointC h 42 0 55 1 (by decide)),⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩,⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 41 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 47 0 (by decide)),⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 22 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩,⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (.fork (leaf 72020360470531) (leaf 72022507954179))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (leaf 4342021))))) (.fork (.fork (.fork (leaf 12645390409731) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 4342023)))) (.fork (.fork (leaf 4374791) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (.fork (leaf 40134926082057) (leaf 48933166587913)) (.fork (leaf 57729259741193) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 43431850270727) (.fork (leaf 43433863553039) (leaf 43433863536647))) (.fork (.fork (leaf 61028197326863) (leaf 79716807745551)) (.fork (leaf 79716807745545) (leaf 673463561658670717739598970888)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4309265))) (.fork (.fork (leaf 4342033) (leaf 29139004497941)) (.fork (leaf 29138736029701) (leaf 46732801155093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (.fork (leaf 31339638366229) (leaf 64327134912533))) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959))) (.fork (.fork (leaf 48934106112023) (leaf 4210967)) (.fork (leaf 4342039) (leaf 693292364427837485998026162184))))) (.fork (.fork (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580))) (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 53332286906393) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4342041))) (.fork (.fork (leaf 4374809) (leaf 85218258313243)) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (leaf 4292891) (.fork (leaf 52228882915351) (leaf 53328528793625))) (.fork (leaf 53328528777241) (.fork (leaf 35736342700049) (leaf 53328528744465)))) (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 70925010083873))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 29140078338053) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 30239724199943) (leaf 34638307647527)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)))) (.fork (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (leaf 4276521)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358441) (.fork (leaf 32438747504683) (leaf 58827026571307))) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95110776053773)))) (.fork (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95115071070253))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (leaf 95111849811981))))) (.fork (.fork (.fork (leaf 95115071037453) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4210991) (leaf 26941189365801))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605737) (leaf 26941055115281)))))) (.fork (.fork (.fork (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 31339772813363)))) (.fork (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4227381)) (.fork (leaf 4243765) (leaf 4358453))))) (.fork (.fork (.fork (leaf 4374837) (.fork (leaf 34638307680279) (leaf 30239992635415))) (.fork (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835412069279418597398) (leaf 767577832769376733023948816406)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4358455) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 35737953558553) (leaf 31339772715033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 31339638497305))) (.fork (leaf 35737953443865) (.fork (leaf 34638576115739) (leaf 67624193450011)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (.fork (leaf 35738356244535) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 787387293610801321311109234718))))) (.fork (.fork (.fork (leaf 787387293610801321311109300254) (.fork (leaf 4211007) (leaf 4260159))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4358465)) (.fork (leaf 4399639) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 46734143692805))) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 4243781) (leaf 47834058006599)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (.fork (leaf 44535523123271) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))))) (.fork (.fork (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (leaf 4342089)))) (.fork (.fork (leaf 4391241) (.fork (leaf 817101480593356629586108497930) (leaf 4292939))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (leaf 53332689952847))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826438225999) (.fork (leaf 4211023) (leaf 4309327))) (.fork (leaf 53331750412361) (.fork (leaf 53331750412305) (leaf 53331750363153)))) (.fork (.fork (leaf 841863304062557166928214392852) (.fork (leaf 4243797) (leaf 4342101))) (.fork (.fork (leaf 53332690018391) (leaf 53332287348809)) (.fork (leaf 53332287348761) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 53332287332425) (.fork (leaf 53332287332377) (leaf 48933972287513))) (.fork (leaf 53332287234073) (.fork (leaf 52233044189211) (leaf 68725987057755)))) (.fork (.fork (leaf 68725987057749) (.fork (leaf 68725987057693) (leaf 70926889394269))) (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 53332690001951) (leaf 53332689936415)))))) (.fork (.fork (.fork (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)))) (.fork (.fork (leaf 4227425) (.fork (leaf 4292961) (leaf 4325729))) (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 4211043) (.fork (leaf 4276579) (leaf 4358499))) (.fork (.fork (leaf 57731139264581) (leaf 57731273269289)) (.fork (leaf 57731139051561) (leaf 62129453998121)))) (.fork (.fork (leaf 61030076637231) (.fork (leaf 61029808201775) (leaf 906244044492249402425136169006))) (.fork (.fork (leaf 4211055) (leaf 4334095)) (.fork (leaf 65428660183091) (leaf 68727329415221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 926053502972490749277473914966))) (.fork (leaf 4211063) (.fork (leaf 4301323) (leaf 137997233135739)))) (.fork (.fork (leaf 137997098901619) (.fork (leaf 137997098901611) (leaf 137997098901595))) (.fork (.fork (leaf 137997098901563) (leaf 940910596906454227163330347068)) (.fork (leaf 4268551) (leaf 4358525))))) (.fork (.fork (.fork (leaf 4391293) (.fork (leaf 4235779) (leaf 70927023841377))) (.fork (.fork (leaf 70926889394241) (leaf 70926084087873)) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4571523) (leaf 77524764762243)))))) (.fork (.fork (.fork (.fork (leaf 108311090339971) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 92918464454789) (leaf 970605443289509498214958530568))) (.fork (.fork (leaf 4424073) (leaf 4456841)) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 112711552868493))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 985462537371051437238592258062) (leaf 4456847))) (.fork (.fork (leaf 4489615) (leaf 4571535)) (.fork (leaf 88520417992841) (leaf 114909770817679)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88520417992721) (.fork (leaf 114909770817673) (leaf 88520417943569))) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))) (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 87421711769627) (leaf 120407060602907))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 4571547) (.fork (leaf 103914654638235) (leaf 121506840682651))) (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 106113677910161))) (.fork (.fork (leaf 106113677893777) (leaf 1030033819615609698666218192928)) (.fork (leaf 4538785) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 100617059377319)) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 101717107876007)) (.fork (leaf 105015642808487) (leaf 4407719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (.fork (leaf 4571559) (leaf 128104447402121))) (.fork (leaf 128105521160329) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))) (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 4473257) (leaf 4571561))))) (.fork (.fork (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 97318390292525))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (leaf 130303739125805)))) (.fork (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (leaf 130303739076653)))))) (.fork (.fork (.fork (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4440493) (leaf 96218744414351)))) (.fork (.fork (leaf 105015105871919) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))))) (.fork (.fork (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 4407727) (leaf 4489647))) (.fork (.fork (leaf 4506031) (leaf 97318524526761)) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (leaf 132503030833297)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905640845493) (.fork (leaf 1084509830362486425114991837238) (leaf 1084509830362490931463398277174))) (.fork (leaf 1084509830141125496230477217846) (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)))) (.fork (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 4407735) (leaf 106115288719541))) (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 136901614297257) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 136901614280873) (leaf 136902151184553))) (.fork (leaf 105015911211163) (.fork (leaf 106115557187757) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 106115691405495) (leaf 106115691405487))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047)))))) (.fork (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 140200551833775) (.fork (leaf 141304358510783) (leaf 106115557171361)))) (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (leaf 124808194449539)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 1119166712108022117865006071876) (leaf 121510330736837))) (.fork (.fork (leaf 4473285) (leaf 120410416455883)) (.fork (leaf 1134023806189564056888371396682) (leaf 4407755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4538827))) (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883411369896696709196)))) (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 4424141) (leaf 4440525))) (.fork (.fork (leaf 131405532717199) (leaf 1143928535577249675705230409806)) (.fork (leaf 132507191877839) (leaf 4407759))))) (.fork (.fork (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 132505178595473))) (.fork (.fork (leaf 132505178579089) (leaf 119311441764563)) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)))) (.fork (.fork (leaf 136905641107669) (.fork (leaf 1163737994057486516208356474966) (leaf 1163737994057491022556762914902))) (.fork (.fork (leaf 4473303) (leaf 136903762043093)) (.fork (leaf 122610379350171) (leaf 121510733373595)))))) (.fork (.fork (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 121510733455565))) (.fork (leaf 121510330736797) (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)))) (.fork (.fork (leaf 140202699612375) (.fork (leaf 140202699579599) (leaf 4563499))) (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136904835915945)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136904835899561))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 141303956250857) (leaf 131407411962059)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (.fork (leaf 132507057873069) (leaf 132507057823917))) (.fork (leaf 132507057627309) (.fork (leaf 140203907735787) (leaf 132507192090799)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (.fork (leaf 132507191861423) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 140203773255855))))) (.fork (.fork (.fork (leaf 141304358904047) (.fork (leaf 132507192107241) (leaf 141303419363561))) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))) (.fork (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (leaf 4506097)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017))) (.fork (leaf 138005018599603) (.fork (leaf 136905641320661) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 140204444672243) (leaf 136905775538391))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 140204310192311) (.fork (leaf 136905641238713) (leaf 136904835801273))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4497955))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 140204578857083) (leaf 140204578791643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578791611) (.fork (leaf 140204578791547) (leaf 140204578660475))) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 140204310388927)))) (.fork (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411))) (.fork (.fork (leaf 4489727) (leaf 4522495)) (.fork (leaf 141304358969585) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304358904001) (.fork (leaf 141303956250817) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1171471) (leaf 1237015)))) (.fork (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103))) (.fork (.fork (leaf 1384489) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1695823)))) (.fork (.fork (leaf 1712209) (.fork (leaf 1777753) (leaf 1810525))) (.fork (.fork (leaf 1826911) (leaf 1908841)) (.fork (leaf 1925227) (leaf 1957999))))) (.fork (.fork (.fork (leaf 1974385) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (leaf 96216998600721)))) (.fork (.fork (leaf 99515533533201) (.fork (leaf 118207231483921) (leaf 137998441078801))) (.fork (.fork (leaf 99517815234611) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 11275427880))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678081070) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10201751576)))) (.fork (.fork (leaf 11275493416) (.fork (leaf 11678146606) (leaf 12215017526))) (.fork (.fork (leaf 12886106176) (leaf 13691412556)) (.fork (leaf 14228283476) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 92369177608216) (.fork (leaf 95667712540696) (leaf 100065759117336)))) (.fork (.fork (leaf 105563317338136) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 136349643374616) (leaf 11275624488)))))) (.fork (.fork (.fork (.fork (leaf 11678277678) (.fork (leaf 12215148598) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 95668786282536) (.fork (leaf 100066832859176) (leaf 105564391079976))) (.fork (.fork (leaf 13087604776) (leaf 112161460944936)) (.fork (leaf 113260972589096) (leaf 116559507521576))))) (.fork (.fork (.fork (leaf 117659019165736) (.fork (leaf 136350717116456) (leaf 100067235512366))) (.fork (.fork (leaf 105564793733166) (leaf 13087653934)) (.fork (leaf 112161863598126) (leaf 113261375242286)))) (.fork (.fork (leaf 117659421818926) (.fork (leaf 136351119769646) (leaf 105565330604086))) (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 136351656640566) (leaf 112163071557696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113262583201856) (.fork (leaf 136352327729216) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 14227767363)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 113263388508236) (leaf 117661435084876))) (.fork (.fork (leaf 136353133035596) (leaf 136353267253326)) (.fork (leaf 136353669906516) (leaf 2236427))))) (.fork (.fork (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2433035))) (.fork (.fork (leaf 2433163) (leaf 2531339)) (.fork (leaf 2629643) (leaf 2629771)))) (.fork (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2891787))) (.fork (.fork (leaf 3285003) (leaf 3285131)) (.fork (leaf 3530891) (leaf 3678219)))))) (.fork (.fork (.fork (.fork (leaf 3678347) (.fork (leaf 4071435) (leaf 4071563))) (.fork (leaf 2302099) (.fork (leaf 2433171) (leaf 2531475)))) (.fork (.fork (leaf 2629779) (.fork (leaf 3596435) (leaf 3678355))) (.fork (.fork (leaf 3842195) (leaf 4071571)) (.fork (leaf 19932577816) (leaf 20335231000))))) (.fork (.fork (.fork (leaf 21543190552) (.fork (leaf 22482714648) (leaf 26911899672))) (.fork (.fork (leaf 28522512408) (leaf 28925165592)) (.fork (leaf 29462036504) (leaf 30133125144)))) (.fork (.fork (leaf 30938431512) (.fork (leaf 33354350616) (leaf 2236451))) (.fork (.fork (leaf 2236579) (leaf 2301987)) (.fork (leaf 2433059) (leaf 2433187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2629795))) (.fork (leaf 2695203) (.fork (leaf 2695331) (leaf 2891811)))) (.fork (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3530915))) (.fork (.fork (leaf 3678243) (leaf 3678371)) (.fork (leaf 3776675) (leaf 4071459))))) (.fork (.fork (.fork (leaf 4071587) (.fork (leaf 18322096168) (leaf 19932708904))) (.fork (leaf 20335362088) (.fork (leaf 21543321640) (leaf 22080192552)))) (.fork (.fork (leaf 22885498920) (.fork (leaf 23690805288) (leaf 26912030760))) (.fork (.fork (leaf 30133256232) (leaf 33354481704)) (.fork (leaf 33891352616) (leaf 18322145326)))))) (.fork (.fork (.fork (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 23690854446))) (.fork (leaf 26912079918) (.fork (leaf 30133305390) (leaf 33354530862)))) (.fork (.fork (leaf 18322210870) (.fork (leaf 19932823606) (leaf 21543436342))) (.fork (.fork (leaf 22080307254) (leaf 26912145462)) (.fork (leaf 33354596406) (leaf 18322292800))))) (.fork (.fork (.fork (leaf 19932905536) (.fork (leaf 21543518272) (leaf 22080389184))) (.fork (.fork (leaf 26912227392) (leaf 30133452864)) (.fork (leaf 33354678336) (leaf 2236483)))) (.fork (.fork (leaf 2236611) (.fork (leaf 2302019) (leaf 2433091))) (.fork (.fork (leaf 2433219) (leaf 2531395)) (.fork (leaf 2629699) (leaf 2629827))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2695235) (.fork (leaf 2695363) (leaf 2744387))) (.fork (leaf 2891843) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (leaf 3530947) (.fork (leaf 3678275) (leaf 3678403))) (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (leaf 18322391116))))) (.fork (.fork (.fork (leaf 18859262028) (.fork (leaf 19933003852) (leaf 20335657036))) (.fork (.fork (leaf 20738310220) (leaf 21543616588)) (.fork (leaf 23691100236) (leaf 26912325708)))) (.fork (.fork (leaf 28522938444) (.fork (leaf 28925591628) (leaf 29462462540))) (.fork (.fork (leaf 30133551180) (leaf 33354776652)) (.fork (leaf 33891647564) (leaf 34294300748)))))) (.fork (.fork (.fork (.fork (leaf 18322407502) (.fork (leaf 19933020238) (leaf 21543632974))) (.fork (leaf 22080503886) (.fork (leaf 28925608014) (leaf 33354793038)))) (.fork (.fork (leaf 19933069396) (.fork (leaf 21543682132) (leaf 25570213972))) (.fork (.fork (leaf 26912391252) (leaf 33354842196)) (.fork (leaf 18322473046) (leaf 19933085782))))) (.fork (.fork (.fork (leaf 33354858582) (.fork (leaf 18322751608) (leaf 18859622520))) (.fork (.fork (leaf 19933364344) (leaf 21543977080)) (.fork (leaf 22080847992) (leaf 22886154360)))) (.fork (.fork (leaf 23691460728) (.fork (leaf 26912686200) (leaf 28523298936))) (.fork (.fork (leaf 28925952120) (leaf 30133911672)) (.fork (leaf 30939218040) (leaf 33355137144)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,329669314667782341886561420658827857922,186104251986542214890497141950568992774,43974660955555465882030788471492616,204715715923834479875035254791665913867,22717804197570936019325552790081549,2795589178279578608743152335584827031729545696354209435665,4536095224758256227553485590556,32886730854116157514563312765433374896712696565794,25151990491887668129870123727786020,225985959915699185630443349819848953894,2177945403340812686520137377560824216293415,281815159094122286975633414628268478507,334986226591506927531424742891830644780,36348613619248819020206102291976242,180781498580256658232740009300354928692,252573765581478272060221599536183152700,196739373710084838569004015051107209278,3169205089899514502266808700991,145237708867,143085244484,281815159004971260743622292214492958790,147387617351,139865002058,281811264772426257750606996552715341900,223676219365146526047014990,285803329829589708031888176537700601936,1484759985806680735895459857299617038740705919328587859,232136189705797301749682260,1393966071032206892330924618769496099524695,2341300881777161219535163002824500014649432,212692057929625910616795628322530791517,25962752094399687139706233443356787,36348613611995264012430942070116503,1644360053834124851057981014944967000494312,24016036828635119678110564402598123,3169205088866370713557492830449,34401264525765547754731697400451326,186104252075671479867369263687937560841,43162096766047774152942870219264266,285804709201814690946484862032551547150,43242750948432238402841872903016864,40242836255903469238386607994999203,285803329997958015855437189731939979685,285804709538530755002259443106014761382,3149471794041146863022618120615,4199373111202938668743448072616,34401432955729768821830085427597738,3038615127756027287282307997602845696672061105325309525448491050906035135838589355,2860758478687186070357928298393668169030670557781279390932927753466586063458177452,285803329829594543882776625237187826093,297767842154862020708585894520412967343,25962722349988821341376621411570098,265862395022569459364472591800288678324,329669314667782341886507307093751009719,32454242362093741088905258800255418,2341300877963929563555027474510490168103355,4912455596463784758257670164925,148459852222,334986145461866096401557601740264313280,37321971159045143031472553543995842,2341300881777161219535163002771723456516547,149533594052,36348603640774365979220955191316934,3961659608259324773984574607817,285803329997958016003047179914728378826,34401314102605517420796239815283149,24015016763624158979734246875468240,4912455596463820795857493037521,329669314529129430118844100839923421651,334986145461851585601670849906387718612,44542568424457712653901311507501526,40242836263157024156124961383420376,15482428893052420630972750641183144145336020859793206172553445759110497510352111276511,41945152189828673927506035142103520,27099339509208760423651869536489954,38133366589275718217158620500136420,24016036850396227171037260188619238,204715715923870748239973569215937516008,32453915510860388584745727925981673,16714210981492461002214066117612011,30830976061325863755319076650914286,3268289863133308068728265839087,4912454387537965143628763894258,200727545010060170946699873308924908019,4068701553610868621016620814004300423755983037813241754992549269837135831861989877,305741993383089884747231710163694391799,11280364530980378038400388012060403033425221266563219853818,305741587804222453912633502745214980604,3941850149484205748954369036797,291120890849837897745372305292482318846,4476666848432088471460024291839]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 26423151294775467162131141942680768183618983923177434587804029872422783003587405097558959915392971239696885488892171692058483398642090864808665106064922166481436702833842178371350477702248517247961088327056679102242142454229403473888050163650020185980932347748689432121263813702710838179686927386733847817458015997490110539283432331653875093659459516052260232222544610001066395984682041969017951924114466371178708165684538918372647047222231387319987236549467641139145119422038388197081245581685130733832023828550552905056673271486234318283449795419433035895635526780146328295045774371052354140088104897623526741418325283078306412860834443469147354706409200728867026464064771868349968120546200548046440190645486041236078348808714453572422322697252362328990897934868693062563407081530155698257580938564487434030874303667018254614724859438018818904444301641062997283796307821502035331323076544858866517780611268415934778227993719230662961108867640757016243408046238341914174781083236636587959101600731030961962536673460936000829326281861526923374743836463403643994332863532338576121114474298501280017250632688407932423796766707945621832124570309819484212286686218382312397708663761151615899038629313850316055276598589376509073743162820896768761966188674425404760456181161050534425936116625116835995925357120772700543820765917258997120089836387878549424164581124340757894699908173575349725052435208340014007367500445719294016706724603844199592477423107710333971032135359277009396876596725383321572798693141601080476349646954838565385144038138813053634028211058610143004667912199238958810262131028840504641272156061065940809185875041336501891209258258239832603413473319145508617777507399771669439566432802224074884839143090640852382688859779764182345079567568395892306090283053872949239748543233478276511562981813231776905136477715489038733425804827649388758944820128234984300530820297014996439349284465370857173227689287243098260656403034470025141800739130413786751473822571684584775619674398069973584966647068721541470865528379538092491967716672826580627410615281554715950020675182133725227104394266258531709479161833505137462545323305980787101420480870333316653745011518297806208653739748322942753685452321812228855743320390080986695690310608818513180975741769753315920505260378126534079422951861120976840521869782589211533821973367251180314920876866937984749450375193678490859385456338881981727239948088189011385353598638803382988087616231490344712008323655886431940457885879826122450322300650772219586107884168501085320146633334256497141032979398087007669461102375259742780095512761434240910270533169300837428555812718562310620279382123528749920681121500525522386469940849825034049944047844045003521169897591298136426332248957947788670392619700814466304895469084064721192327001733337284825133462965254792575932435187451133316458718167174190579703949329999244031844763335649366177782271388405781342171862181180991139027040282991430021574543367021794196676879194529678309425133300410257121536194368856862708189664939897850179810212693344087575843967539196592346167136971095738741986833061140498863733041114084641107759601559201038564576224149611436198385201584422075244480634315156781861232122456532105558324744284140300803009930799956630288107173507989634920673289094343124225862135971927504848742)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [24502874109260193320881697697501700,265862475864968302991017218532130722310,24502874146735860711267074377716231,40242836263157024156072184019194388,33330803127180235743379677646368846980927430668800167540622022813550501202038191723030,265862475865002157194043504385235358232,22068856212264766416218882123764253,2341300879505531343926175861288243801035294,4090933634744756871291721109361801403242578725966650971439081574369949658006327862,138791064122,138791326267,138790277693,138791588414,138792112703,138793161280,138793423425,41944676733798531495709248820712002,41944914447302065171209562179834435,139865526853,139866051142,145237447240,145240330825,145237971530,145238626891,145238757964,4009416003921362728959752469679852214935108805664433786204346986825084309486342733,4009416003921686269713527135915685116113876656762040014355303435228378814739812942,146312434256,44218049870799285927118155486925393,140937826898,140938351187,140939399764,42593713841115384949275560861864533,142011306582,142013338199,143087669848,143085310553,143086883418,143085048411,143087276638,144159052383,144159969888,147386503778,147384996451,147385913956,148457951845,148461097574,148458934887,149531693673,149532217962,150606156395,150607008364,150605435501,150606221934,150605369967,4157629878145127459101923330490972736987294386036453708174852694355213115425460848,4157629878145450999855697996726805638166062237134059936325809142758507620678931057,42269848960903835281478738002481778,43243404621879115461828206064210547,41945350216704183943947613135671924,43243424431337890851080237217976949,43567942984996317577863393238553206,44217990394058842542234905365320311,34401264526974030852492955592594040,25963197756440607443559670334100089,40242836246231619887554211526120058,37159692081219635016118158491751035,30830976061325863755319075576124028,2931508511770125558515583160957,2931520601028285667213412930174,37322020676646271670718814619046527,32291636424574613711617968346075776,3169281252668872081673844429441,4437086614293784211702045217410,4437010451524426632295009489539,4437086614293820249297304687236,3624840776211147409582806471302,4912455596463784758257938600583,3307889435804919377075756274312,3307908778618033211142551573129,2753282622960706511864854680202,3704068939906147500674024936075,2931567749578026538715247284876,2931509719957967308410813944461,3248480404358026903089242706574,3248480404358026903088705835663,3149471794041146863020470637200,4714380351965818014969986159249,5051104882929962842485103202962,215350837716757361802056450171237143187,4199315081582879438439014732436,4199373110022220940639400628885,4199373111202938668743985861270,4912455596463820795851050586775,4912437462133768681051288769176,4120135278462438794664872776345,3882421773158037992859834127003,4437086614293820240499064181404,4437086614293820249297305211549,4437086614293820249295157203614,2931567749577900431328611144352,2931567749578026538715784155810,3248480404358026903089244672676,3248461060364195340917863092901,3248480403177309174984658391718,3248480404357900795702069695143,24014927634359034497631122274652841,36348613611995264012428742509990570,34401432955729768767786889899152043,36348613544294680262278551577203372,40242836263157023597555461481075374,4437085405367964597072870511279,4199373111055364716153771659952,3307929330356966659838521578162,2931530272877618485211369181875,40242836263157024156124960578114228,36348613619248818930118715507741365,40891863459698679883016460899717814,1039008215337931488284745685017321660376055727480297566107555453402753807700608347174416618167,181245115454917082018488752111769658049384592708280,168823957093254055133703095283208956804547094123193,1039008217037944654582662718707360409304747321105757814320755063118816623963637637596377944763,26611551472501989533895802172478140,354244615838900883189965544579389297342,34238985495089327314007140776121024,285803330275256584802972368094839116481,10544766670267242386942714080437423178983288814222006817474,19983776327666737325173413738646118295877882567,30830976061325863755319075576910537,147926982216572374331336302392371504008464217105842445632127746593030503384718764695398872505417896653,265862395022569459364706811967606887120,4061290861004593358741877072495261193188552151990391685012742976194714239851991762,1039013190695089686117217951711212329783521695524585824146699613023151679483575513252269298387,372203474579307724337596985681841820373,40242836263157024156074383848739542,40242836246231324307301269732037335,163707363415856724000925370810305104239307542401754,36348613544293942248382821322199772,19983776343617473274592404213491803012799566560,1341079759840499971006083916684386130050996685400183521,25962752094399687247816819930993378,3961659608259324773984574411491,36348613619248818930129712503493351,37240900967143111301280301044536040,41378641290188386404907991969534700,1039008216794933164691158641775246569976259617043326845643265583465369797267533503887045989101,4157629878145127459103329572928181954457804349785651215852805677693075536095908595,2945653665003042088581688901435088437089012,28559851265248772599960081387229944,41378651200962698327480341269287673,101031712917163576577144178273707365117,204715715923870747649659740058528387841,6277865060527422088366413009979158086380620170782514615047,11106822023783224527633893898059010398726394633,34238985495089327422093531833013003,37159860451945310204367207345001229,4098344328455621567046461228603733745636930117636843247064603394681024013720261391,285803329859305104825625751834766807824,233962301564951795799655930503409701650,25962752021863400093087530986476310,32453905642403350847595833979310871,24014927625896553688260121381278488,265862476172013705378482625205320028953,751327671079381300143742187551609514912241527158018842,36348613619248819002193903611187996,24014927634359181999515117696553758,36348613619248819020188510105637664,41378651200962255605622576806564641,41378651200962255191273814338540322,40891873363221060201375107441660707,24015403004543931401038843735184165,285803329839493228493781202322612228902,36348603708474949747400941826478892,41378651200962255605637966211027757,36348613544294680244259755021210414,233962301564917944548577176378059789103,36348613544294532688325962169226033,40242836246231619437187652528804659,4199393671353677495840956224312,36348613619257083251618719209001786,233962301257902770029004739477326795579,2931567749430542671314674815804,2931530272730134617810258924363,93546854695824578588059321563192240108588988371789,297767842768954025997386648549674226514,28684021980977667692835117270066135139770119913905069221099087259408169353397123027208538291696582576734449137007807137107212726468341928167057431312808856227255195,36348613619257083251634114519372731,1039013190695334239009576695127894234540494851418226844722937631287687840747692768656919466951,4912455596463820727671933408202,1526637853722836656681257689843590024141258607054296018,2931567750906282192812317610963,1039013190695378752022956606838290618364934961240610814882194631004048660824711265288022234077,36348613611995263976402144514282484,36348613619257083251623117523522550,4679299420636255592893906447379498218490513772129167959868947622757398857977139299579563959417369492617008127]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1791359683665217054286426170675054110292818807640259639725678542192774432708515838512229275782420131118708642945544603252041004365524098440444902489334058323117657329209208965860790470466161939869455019010976997180781520867899170841738764674671794896200430419302394326774317506130044896695984734219609148268104420401841131957526302428887016874349977799378598050954482249039176232540315763407123735924349148749239226593228816623344402059362213087426658585173831703004704397542281559348211318969783402060787175683559187531945712404168855866678601721286660309576851556639579236775718924587777089013641492045578357381533153023423612277645097067997508663394718839787925158332661405745868772966943796214515272396621757257684313054715708944644318748140794090080003851456453012016755592709459311215088141142331427822259153435403510921508749902981441616778454603452507704243391013708431425930792857852530978012382106584682113961847571137120513882812048423037841768565607155442458237894658285147376812125631395092111508145966498363096420763464770447468706896567050947271823030621184403410437091945611920580933705537926224196713917375027037369328672496029136301763825458766373317738452265222486584488142355389446205108025097344383768655217452332532751516775051847903145977401916378596800684520774436452198385655925211226329873375333400063164928244063420168489804558032769163352267270143095960810709566271388072275591960756698373376514057788622415615398568245402524827533183237441584953349386590309578162403345274800601014756324426263639888540601747052189227385381802219372179909723283025575939144696778929145167961459532759259961089782528912229313972879744972851670559445891816665080698930946326896954049011347467532977853755575493398828665895512917346445902124483713868930097976615116323189521405090832793989755031381536898945025518568573445824743422928833144829070180956219712171644440336503933079723234922183760583571699986456549846343923242454529768827827539589128674648803986617343139667705238726091936798513898066921688692059829420544159756425074134318323500450997108674883020652762070710225909013237437602308351100064739613270415953935392784078903091714082351294891009369814797872781440485957031477371879143610333544033550227690115024541959566135994684886965917351897771072063395428497619094171648838462758694540396312949225767232101901529250579789087546197677974370504914561310558532549599164539727891521313685129224749834262693236393217475353051451227882577346697648400931302554604515547806489413613307318804044562670670954765054187951139117222800510709685371460502673155767255841385623539617711969969278727303845669732612477190898168991027123598228190467734762466048931186667555614366430245660173358799157881482776921931785399075967521244834541726564154042635931432643616013835630210267372060029267451157610489488534072687134286565739764414198634974193269666667761238676295197343904372620435154049299917252997922539847860066181286332539025787550936754588305001731789667005147657406715949261988363367279227913789367018685352334060008011210354783229748523893887661604459844852231512630754198332354285766125990218039604444096368450195584906775997542595424975997115795747656303101296452877878109043008124030583189864253699700683958487804223008597999024053752083859935892224379468272948231404315647891850012031285498287318654984172942549566970931552626040703305445042746313311532079259100118214492751388049374315636099187797679343020520812464484490881472227034072177443143334478153052767164483473386891871384236219399458568510235335164210012937949796113233658586670535603461120178302523452134810933628293786595539916529684350284663037453813403335752650172229195469493694242883333486174051697636284999132134235014228124874610134186230420399041635282798488527746975839454723390442278)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [348928272010818129802198241841128772698,15482503037085149273409159288215055994704037824922455243950216585524059515289807721568,40242836263157024156074383580238945,40242836246231324307301269463536738,3248480404358008888690196354152,88431287059663199562113333663126607758584455468137,1039013688018548460143413910876900127432902119120752931318284213947779745034609609429384336494,233962301535207383458027994200604152943,52093929536524157817971,4009548080819773783172921808755187737584602604410571915132800784941554696371737716,138253991962742876746046859520825103478,1039008217038011361681903183978723656391568114188129847886039219085320310218398662429894939767,19148843016445345784024781799429242,28559851377683448706722867151115387,41378651200962698327495732555650173,354245183993966258135752028319805183103,4068701553610868621016620814004300423755983037148140929724193728921618539360720001,26611551483382321910427464744834178,269408099157023010857464874322448136472502234062623877,362234832558000212017263669949102101639,285803329829580036330057194135986017417,4437085413632196007489959269514,150114232941355386255983009333943498802270695835830980921971864327575324009742662509523918244093006990,2236876382549991687957196139791024537142946536606183000235408912553120387889768687179843146899,186104251986539796595883853344057595029,200727545634048443732645679314963469464,627198254804693758206964031269418387785613918969811398303954772545289766364976417492165676800083216143518,24015403000916416018380011912565919,329669314667782341296247521126498342049,126832664879801542847767832889057738708615477861764753358440213892368415875751119054541997,34401432955731096933360196986868910,2901971893925831704530549098773975979365551,5376669747372673187180576126574955877063101736954550256895985389288565557997772563486757217639489994731764865115848021171,5376669747372673187180576126574955877063101736954550256895985389288565557997772563486757217639489994731764880509547680951,627198254804693758206964031269418387785613918969811398304320147954622492094527338700344783583794218243256,24016086405474498940258565040116924,1287202962679106736687261877917840783126101621098419392,25962752021862366931282223063635138,627198254804693758206964031269418387785613918969811398304320147954628473620508381702105191218433449104582,1377018814961397298710094143134070100016189727008232647,265862475865004573717246933364547753160,196739779833647096794409754901029819594,4437085412451604391172205089996,40242836263157024156127160138372302,24015095995414188626730668753360079,40242836246231619959664587495085272,40242836263157024156133766066607321,269408099157033899893044085076450046244453651451057371,627198254804693758206964031269418387785613918969811398304320147954621827480529446242408295651467059107038,24989711416483701102559725712348384,329669314667782341296247591502758712545,36348613611995264102518327780742370,24014927634359919941346655232824550,40242836263157023633650230003930343,354245183993957794326849152608494523625,76562286963463593531123538973317674290236074092994555457025729070469861053586245731717430279023989996,24014897915335315691232747059418350,4437085413632196022885269640431,24014917721167018437698118224188656,163707095806951563424863613256766459896982276576499,11280538133259982205459231384879482356524236259778277807348,334986226650931677965451300632585311480,8511596058176360618822962166926935139463082112329534581045125424389772723680742665288201711031545,627198254804693758206964031269418387785613918969811398303954772545289766527314938199928959519434041562364,265862476172014913714006429475520648446,212686865157322237048653658938628543743,212686864563100137711684613937781183744,4199393661761154389335370634498,627198254804693758206964031269418387785613918969811398303954772545289766527314938200666955383171990000900,41468604950067456087305,233962301564917944991317048532981880075,2703702151933648721566110946572,5810288158846330778245313383941983844601849631514513260925286461379856,87771946927976529643821646225625752216535833188688794685113568085594098102488722543845821802673706260,25962752021862366931282220647486742,9345982295344676944717228878578817662382333263304999445426822032431100613099398855922930803643673,196739779833645886687998519554443842843,2931567749135250637747737105692,5138008103360051267231449344159075432739749224200694974905997496691008321544016166218134301141806645799654685,204715715834672573900997489475398571299,36347989616469661018706706166715684,1137511577891686624730932940520992638815472457087587621,329669314667782337754148404206656460076,627198254804693758206964031269418387785613918969811398303954772545289101750978525034229314968548039300398,41378651200962697913131583367779631,6277865080990853752846599066452326571351056734298976556348,334986226591490000208748882253810767206,364510647879031658253562280959355778842932592277450033773162459944697935327951275215252123325598409736642167937537385,2700778631646068291820592459300206359778700,8511596058176178463950734658637796655575533031693256681380551537565780660384403803768028718536077,36348613544294975410161736666748303,28559851261621995177147189905331601,26286993318060046896767398479762834,126832057536368589878508994753091022995123990170934761487738702807953345666578167379694996,4697656369089957537027538192333578855379345076649029538823256893352606803544121201906903261591607542861108703,4697656369089957537027538192333578855379304636729028812863564892829976274098110746190269450732885887445734880,291385510933387988787664353,2582563900555196542855478752646939072028960423764825276429063979384016310014558118348494179839808354361938253494261749247]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 24813534883418311394754404175789933425959936269051547076238799641395884550014484598075468703821404798547303124837044547786143393617807838091391659528434822533894093769639261049031926458039232969107636919300229643549063541198291992769267518491654092845045039829995467124365394017878153840632428494465412238902736274630982951569516133384714740014475427682657001840915342339490192316903994433844002207739437118333926463683068981738129018568218658347356530762147988405218484556019801563262940607327020094963737527335636898937810734477890302564331622318481563412288656378719856763484266938539173443296679330396187715462963557239468114622743850156998936393673404888205298920339542072307330752024001556567165551206490100902682627849946704987043397054416696129688415991444337446933234038356876463575532244506032439998933211335480705322290552086140779118088084559671201236638869643537254185450392260428218972182882969759926358953881444313663378112487133177535390832315036207212093876320327874228187215925783733695153419084494751379230810002533931328089257100309621141610736081103492630919438753670783268878404287459057730285741191445037557086564419258606657346267920478629125063750055581954199834776192927129555690750600875367252747198463068709990810534673764334902653656867234934066344348509081315199694121399041118351992712536217379848710186153216917139426619589922151065970599042436922627420626071193932376476818842692654045333288813807270105316386955139931362074507396697885350808644236961525144104191136416348689707829473832343838794737388979056294105694983527257423348381591764388086934380549698412103542093486796620625023960035506556442238047630746259268380841538149087360873598360619695561075242887269682754997478283120112225510062833717626947528578421842507608444973214607669655017699386258083366785313092515139628254866413055522864460112149613663466691961536319244051867833635387932951614289997678716042224444127236731130803862152998806806886654337513578629097522057575768301326708992981379060507036899161104727466902225475910607054393896013334472319366052669256615434544639596492163888506763204520020695607188285186824101091001709497687323831859683373588347184140054623987870211148964209751270306155592041131606549217144951925316955126122816641198105022896305290169368207999417204568520931583182670910515093948942552237018292912813433751646418428280611547698872923734640152275639170297938133999094081929853222637179273244561564358616667263541097972125951406010253548553765613819954068917343679532463860921947446524196812886085289427788307461749420904219500300907152511157405106304570668886891951790740715787983609650997356756543438130365236971195295685396286823740400197759641478106399567104810814028242873154055716003784514547149737782710177164677329024269408701166554068939092398298333671386032071826033063517383163896961653318824312138711121697210850192239157451107230823800860030562187378117473316262776956791628493752716617680159098634859598643456787019177988205881140525856939602672497806496429176471611143175492408335253778059273121597254589005548094038939944663668228429577372788520836641202964817380123711451666150624911419259049882550011661024944173425869544417434206795043806058206114770435687935736717217435612775637026098684348274986780)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [41378651200961074599653096927499781,40891873363221060489669272447751740,24015403025095670316473141196265022,24014927624687332720740317417150016,334986145461862468295644954169500767812,4912455596463658604682418624069,3169243775968373949579543352905,1595459957349382108992000183049648198050710214917854794,204715715834678618530095582415434683979,25962722349988821341376621411341900,3169277630613869768457377846862,4912447133983083493446827644496,34888101777375073651259213396514385,265862475835275876673440246468148991572,354244615838900884223001227105633670744,285803573386873259675482277098955413081,28559851265248772599962280142050943,4090933634744756882812864652746060142104713144153851144308550020288571813108553348,33512928335829048384011215160111083917178196199352872019685078977935931117443688601222,81210194753627493870415106205942619691611559133642631884475093099488072423167991005112692503209940621,627198254804693758206964031269418387785613918969811398303954772545289101750978535915299597291953596765838,9913353851761168685353406519280104942823676652055985337460338513121102590718748901991295471425172,2204283809478437295785547836902671760924290129593716948632412715194623119751998561846289667739,665273915421749029327865746945322909092634515474690194773132353276045209680417443332056408394316841588385,265862476172035466043487901105787508388,4536115777825355249546074101413,37159692092101738334143883918808742,4437086614293694133112160032423,24016086405474351366305971874010792,3169281252668745956693143197353,2931508511770089520916028692138,36672854840491326993900826643240619,627198254804693758206964031269418387785613918969811398304320147954622492094527338700344783588194949109420,627198254804693758206964031269418387785613918969811398304320147954622492094527338700344747554997199279789,627198254804693758206964031269418387785613918969811398304320147954622492094527332654977779718902943684270,627198254804693758206964031269418387785613918969811398299935509145599793862522636425732912722833186068143,76562286963463593531123538973317674290236074092994555457070330560866759961348608667020172710281057968,32453915507237153225034192329905842,5318275039185573230972252690100,5278660957928441062175480714933,36348613544293942230364024766207670,5120204632899912386988392814263,5278658539781617894542712936121,28559851261621995051026607250609850,3248480405686318590380841637563,126832057743897871299060447263027790086861342063958914921234146948838969495033510794532540,25962752094399687139728229582411453,24015403025097441167866622859056830,2439425821248381021139185121778139779208895,265862475855098635551324661907005347520,265862476172011286936547585587996530369,22124647882680307863585052748018757086106523330,19983776343622017019636671540078572498660529860,44495928696170856720405551874921359722037669955743412325825495598718009683587802150299331460644337110658836436679,163706025371154781616953599482190788302644208735944,18057492946358932413493200975617803845261898982285359068020733808742342177620318938915458153617097,656327998529531474797744151351821034227884666688107385495117060772631458277069801899909735530709239267216497011955409,656327998529531474797744151351821034227884666688107385495117060772631458277069801899909735530709239267231890711615186,137186809556,1211847639609286040160218541454474975819279243373919953991417754257951600731076943147974155264428662167254,41378651200962698327409968498579159,25962445012733657300747364502116059,26611551472500956498200064340235996,5138008103360051267231449344159075432739749224200694974908990652044262010720497223617809495846581097080133343,233962301564951795799818077685403883233,154937996649304294823732040184644721864048277296868,8511596058176178463955259333087821434193598789172980278195120533170477961945148347851202581599973,1039013190695334285146812385919649637111951936792121043614087177811557427965288596007962121958,69726994908579253976751118185243214469614628035641891710354766562464259217455720001046745267757487848,8511596058176178463955259333087821434193598789172980278195120533170477961945148347851202581599978,69726994908579253976810423641115418331796470022937272631609550110941933314789494605605604578954417899,69726994908579253976810418208943901991080511513970749261385877042297303273543627536147489875912922860,1039013190695408394803433427447758077029439430339396706360601680798929441064125338649035380461,1039013190695334285150788034459858926050104567530301287150812139083672575762334143246890014446,69726994908579253976795591397080396444902441771086755076948646236451491483242303486878087080696714992,135618089923703613646759003315150687307559774883208658010700151068527110632076315278383638892920280818,895967623866030263476953366884341368395106500417695498804269326531162231630071682595428159907121212790515,7339766774710519918403204045713399169543781207000060357922054124855404513266852161663993930026293770946975480,7339766774710519918403204045713399169543781207000060235304451192580036236691343086473123939759397333259884281,135618089923703613646840523665261818544620101105948584034976881403468656624292396151559753913109419770,9101175952629596184534364732340867664696561827320661293335410102239586325153672448484412212799079678289745659,1110983392654980002994249755186662784259327828570641677001672058967734660511361340558758851573445801645820,571203542291117916717756764121662341943414327053835870462511425905828272158603229326962367964148836439805,1039013190695334285146812385919649637111951936792121043614087177811557427965288596007962121982,1110983392654980002994553319448536248109387581143543562584287295030560448703000815746858505875395973322496,1039013190695334285150788034459858926050104567530301287150812139083672575762334143246890014466,24015403004543193477223899436586760,36348603698803543262541502466758409,40242826342711010006213884897695502,343611846874858987872655140025574594325,1211811276565986529550776138568481593908174371454016970650940240494263141731937384762265853488051895408407,9171381261204932511828412091348095080017296630266249025305,40242836263157024138059985339193114,1484762178014578799986419645314638128362248706668599071,334986226591504511303081021705903937322,94768699179,627198254804693758206964031269418387785613918969811398304320147954622492256865859408846026138085704701742,73348596419514594498355,147921341859509357746309286073646625461856481070956858320989179556815869835107761425543962845188101941,4679299418448837973751863411736553569557546052343867979988477932904919618574669648643093872950380953795139382,4679299418448837973751864140281852316473077066184734297051404080423139937238596094663899237298526547530061623,4679299418448837973751864140281857744227260065381394776941326362668820559269127296565338586872776918458013496,8511596058176178463958877283736779822055482387674032793153499024102561455940456984349511962957625,4679299418448837973751863715323037569849025801749102659296565534642324516613607022731373956487464529818654522,4679299418448837973751864140281831508094298836615047016466931780616405316907634909357041430790747972931000123,60127369418428579572068847450315003613724672785246403093083394328403289349927046075075664464953766655944598591292,4660468099328255812035155421706205521120658148891657779159789739928017612887122355961544534163362700849400787275687761725,563979546506731916606658372510601662086325680924931439629932473208091074904641787924729262044154009484344368027506494,563979546506731917426944143899103662166088860522357250140952344309369383963366610378706081110350625710350026976368447,449627133865894026294037016861721187451058151280616622729136684452533809616705,18724304450996168323166042478819850421702427104242721531108866029955228456271915697887282560669509,1220808805828762804111795200629697036260737070047326013279422097450031765020063806038014099622952359597896,5138008103360051267231449344159075432739749224200694974905997496691013766061886812095821962216044655523501897,49305743905691667171123208137145921954103067815907651421034027508416152189328960537667326445173779671909771876171,40288013329350044784460,8511596058176178137852163773171363512436396800852838246074577455559947130116669597823756780279629,627198254804693758206964031269418387785613918969811398304320549384380917695913115255505691137642084800334,24097285393923027603906046655764304,281815159004983350592168292084633474897,34401264525765547826800286557706066,2285681695678243203511479794766294637309652102722911895334700543130243383718728289050439358292,7798468738747235598533486054870289926840069496761064037968118073529995027558736354465304871806564879246137175,9101173711791161894740791744853803324915195103865927180512916576647386153540394381243240969577148051047421785,2991094064390740015298436863836,1350361405726991632593307064793224102287197,225985960004830868458990729612585899871,3248592836820578433420333684576,22799528081060079025852177921480546,36347989615260735199092076455139172,297767842709465203822978041957615834981,36348603708474949729382141777057639,36348603698803543172465110799095656,1039013190695356520852412090804779805755100660396155146868289016119156753701903437650497640299,45600675622578395649903,42269215117471162128203851665414000,170161873905298689369823096459868444529,30912491999896868960610888929023860,36347989616469513300632329734068086,47371563053654512605048,3683345480629080322646976575895387066420300528845989957869234430258800936420284281,33512928335829048384007926360536258347516221638563987250066766780129028919756835952506,36348613544294532688310568200705915,281815158925743098524559968990955739007,69726994908581740775139871683870290676603222806381121207285508931701087314425959851652440493769463680,281815158925745516376199193853140670337,36348613619248819002176310619412355,135618056532604915489559091529828226958584058532486317964777358809257697617923272683324512628237244294,426754503997075399563646855,4922357907851473454532463892360,571203542291117916717756764122566967640580859830557998854237945964198210361369141286582730513255720130442,135618089923703613646796059502994689125577449847705247878361225729357050647701244439300715271327684492,16554938541577748509902753100300294110705274284914267850749537969298021311614601505484403724359565,273045939277188564712641537665676898982456201672348954043006811768802272961709408328783758,4912454388718646845140989646735,895967623866030263476953366884341368395106501623021649601444308555910376395018825357070672140653526357904,16714508079845972906102704290699153,34888131550802225155689387042215826,18323802800725973424751627414601506964909515800595261066502841617354475301929633094809505794267027,10794834846150292915297037800674564365531322260,138856393785606277432975212465941412166211096680341,16876708003264511321536722106849174,25800473008111846123168991139436439,188907204782359148681864558178832001623620879849372,285804709508811731431063030512051754909,980554908393378670689491457952,5890275649404794723039798597818159949321022540647891183494919791363178158595390975680190995296472021034178467,115656466502024082693418437148129400742,169496124072596088967437342423305721770,22554980417666104367175560438421419,69726994908581740775139888872310676548469226095693988903378992937660524838234114747748022237159069612,285804709201811064169026018145027430317,2539987491078707047032870990197869316990502191947874765847735852372034875883212371284188562765595965023717023898135375175148485318574,563979546506731917426944143899103662091961115031696655501385008492031642816747807565857847604760182981625828597667760,449627133865854531572945609317128887095639417261959469572196861204901035153329,3683345480629080322648382818332596283890810492595187465547187413596663357090731954,80118163882999447607146502850564091092271077476575608580946906832596613559212622302235075138026030183986388637619,1039013688018548460143413910876900127506467891393022103897837833544069391743557597993893271476,189559041062657358103076193430146169272444182574793813120920330553276729246406462199462104701640161400685788712903407273632700344,285804709479109633116561196507926566841,285804709201811064316636008327815829434,35537307324328882912408855878768572,5051103673118555361937637218252,69726994908579253976462079418165005950466964641255227467100390230371230867374733225805600943214008310,15482503037085149273409159288215055994704037824922456298665250716051078866215599446007,196734181383506071096749467152341538809,285804709439495551859429021114890131451,126832057491904427500884234294520192206007343936885598377103290701525951134737781975586813,40891873363221060489675868712212479]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 144359695771212796340212763806612412029929547953171682511494768760819295225891211031643567009057001632301137155253467663401061636065557135377900227871836342408729397788083138256974334500080622988932990803788457775699495005753551768271424523906382479884721631946080321043880439019135896012149398050747006063378502031224261088758250278138324610055374390131056179392801147576218832525626885804593223156814283298288821885412801248068646211532560582018513537237581011245566893258903125153549087657928279134466763296016822374869311485336219362840400597641001466378603330226767237961958705006546628632385183146848548887307696960279002847872892367921387663068247806411663617485373530961413686540538848691289407540849447523281881719907977921897307393447737816369028099031831723248693036745850761203392167272098341895041941974616640079024845608822981892789839074641299252319638999656868248773702141299422650627130574625792918301053627306718680080229587405037869187499743598152045629207649117036316377715997562943209023671554680458445107929805721776695219667186640815231103139648547144309269132295143706973970490729096587980440195311562455868234618699006632291260080000231333298553649746851540854092677697627170074443340365766435442636827339793883879302970791485469414264606202994479135657191151493174868486665382417502127765429487582426158465886370905869855947889997709197633868581971433718567215751309740630269430245733806975909279213909810033318916585878422109230020643437694605489009956159983633887911926645333304169625411710125715131644928485526518002538489739530597689594119689729102976947006951017158744484268965772340032600725107925615698450898945077988990985904758719026546184242388560031843888896878489425567046744116642391989193715960063534944318132856157771840838803905479771625009414316890090326675389515928792181769926030037341842010634325525841182248727739797300849404457176375713635041419366941050062092119363338745164370801918428456621013276456343481675581960821377098999598616925353968203735977241021872789369423901063598639941244245506868337155686963452247985712307271971675251306730804025682917713872045500929787091322373408243342795106216291938428733726246189755009920489202630664261443005119925922793268957068244045493623461597479606136148725091482637116229176465766538691691285823641694942606257909841244339406112645946570648352117039230519412842797437536255168193050153747493803927816729375368933971289424821205571823236473393164744555788127600397598684274959327222014920354567345992288773243435155568349453247360795668920259296254906547243702858511499110150060930447429677189978443236272291359958540412637820904796301067471023362419324654764422832538274614527465037442780080361129355505064136462255115875565042764305205333480068868907939956018110123787372901353324189207455608964246704902892006254204957439804559610116654665323190277125152412645135712174718131008659206011158344225415368572632129789826024718816830989996514682648312967652890446110161825301328326641563012249812558289451059994975184420976638368570617619905670320174472733429487806514342657862250024707439927960028831260308647109690227215190196237846269236855282423716320574705670416090271417101213983675753012391578101591777971151364278820374615715816517066976788533997916405210510711130479077177321817639421772375173345092065447209365496849721332894776683288046267301809833510468107987337515391417430753543623663798720334450999776590546565333417450683476136501695358075118112131803648575018079157258400884961015250514788384836718571804971513179970843351028335864668843378029144596845852536042091705210367065012849607759582778931377120300002552356495448625639602905739307584559046522570163887679885917524767461652389964838984424177759057804507483742317959328879777423348037759678728028934072007865392896290564293547901)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4437086614293820216304707606530,69726994908583730068085553350938904040456414200790809098835124419197834156121083725488681911161296900,40242826352383154955397185897142277,9345982295344676944717228878578817662382333263304999445437711068172590460642852172080753850554375,4199313872657059819404276307976,1287211732447286754534100815122849225521768033678694410,689573441257739319095797812829809431090017349849540050884017658434124313051289146748612235731599678089415494746609676,13070103765463135331502226614322835946057890073998031689742,24015403000916268444427422236153871,23139531379718915784066918143328389803765159005712135390737345038241788238086726342707776452836933764732151942493091708114960,1110983119115132067229100554791723927988366267322051462411867279942542002408189765438379015212988981418001,36348603708481443163462066356262931,22124647882016342932517726162787234240634722325,44285042350809671117416924427538176289090907155156579202106077065287997463,2814902813746090523622507485805807757531163,44285042350809671460704907605497139172144173186391953823123161226791000099,1039013190695334239008914087027160995500977994643576859512342069947005231574682381868320528420,233962301564917945138836955728106526757,1269252068551100783196012873197446002658504953189996582,204715715834672573900997509266607872062,40242766921589124326005875112581184,135618056532604915489559078863080763679249501708628622951201654027547205429501509539764454786284493084,225985960004830868458990729612585244965,18725465645551156021610743637402199224760286650435645442312644592893449657494588580110430369126796,1210126202607564536791936574411498709895635059662101115124775244776190522067147286989758372346,4337686864567392238325704767877516006206886769953065642939748719725891670955669770450334365653648019389532378374852418043,153394308033391432344081338722231332412078887819129510043915902750308619216282456378487173610258045439]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 471828212374372421523192438457840461595033584934457840135216558279149724841775707498622880333110600427630675472107507925484564930486623701243667732536796932721481232522353654634096918495253420791389406721037635599843811930600287590539169705798725349674667692617745894214018795984610109987335311615882417273776866265380947143318829545138538941180211951690648771613296483157515268050317681439707538638594707358843762090288449313850551329211823834000612852300215660551080556231227088643654262575427213654000048705470686984911874299165217032440294601962592624667640232731846315258846860408738013942481604571106529405971892492855055286022641326749824344782127176661862951473085176005335980014260064383087986824915402876828911295446331291350320612121635251426935372868125019245999614510911945874098213948759881849593213947129618149913479826574743316262340736287096672773942536445401026519378738260074803367041297899976517405001922710636617544022558840427397191275596202858860937179337216500970245407608200658445304199906460989366933902696850275927254550769104479442781061908486747402432355926535270352635590686510518587422157839865478709595485743916333525341171133259780825876409753516594082077521912186452087687500195248063549967291355989159220088467309407142691844221668225269577345526510756481763061851143791628170429350531860592281557959809122931294221512989330261840001907641525305921381856689558707746953891405595809072522235814216119634545355099039362407606277052328446078672452762575849639069172694500791743123881753492893114371223773433859754262237043537873174583494306230470080214100683474324025477446070917393764040586743826566878899096780111462578466207032227680286244134578235559913692523645732775955581796225385094113442769451336317878886850244286497844911195447346814650494145800966999070679976378659567387889978293863853962919322189745357990920289105412056061431019174096775152644057752958316646685306777819339673062898934044350682794144148789249253978018376253753796886318791675253558339422001518870274634500643537947743246835931592060145541962289059078263827597575592663990889630742093192466955450586322592349154980946625598013372014658921736712332197237997091835095539507405116686987242583408107892161139877872256489854798982695130526177376345351200123202712896161438952006207531185504179730837540113873215414618953969860118495318847126699592862188074007397982452539575402449841935026106799685450485019090972195043343725555564355496041632480472020422071029289687117759784399880463859387037575396640680381838155471616380512996752548297813002131709803545377415156211074885067315577104052643952991154660069265634561242405868466105176485385858875604513469454418282915771353715146888079498302909365260399371124003644238580826018753162913794796945999400790582819783522953466263056884396346855915121578939780629191646748906917099686268932414339801599510754500798938134366842)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [329669233478722805689761647648499472898,4679299418448537588327354472776467558297398313112249886696174817772058081978148836435008183746093430656309766,571203542291081248575116512790096137487475380018585176280583198825310494776601325849065063973175519451655,571203542291081248575116512790096137487475380018585176280583198825317140916560438551655016607792807123464,69726994908579253976454652440197282408139084474924948276438378762855285006909341534309700192037870089,571203542291081248575116512790096137487475380018585191247091652560065684565389992366592772013866593917450,4679299418448537588327354472776467558297398313112249886696174817772058081313534838542548623944682616788195851,571203542291081248575116512790096137487475380018585176280583198825311159390609121827315997097082350574093,4679299418448537588327354472776467558297398313112249764090537564776932680850944302967883245993016906844576270,571203542291081248575116512790096137487475380018585176280583198825310494776581513970667021962219087829519,38332820835930419923577687840984822237572286981015551071815064107188699802120477559639466163082084192071591238160,571203542291081248575116512790096137487475380018585191247091652560065683591755098391028977503238216587793,4679299418448537588327354472776467558297398313112249886696174817772058087959674817467129316665335418412177939,38332820835930419923577687840984822237572286981015550067429683730652766353226045819870885858424529262017884822036,571203542291081248575116512790096137487475380018585191247091652560065683591774910269426893426599221369366,4679299418448537588327354472776467558297398313112249886696174817772058079983901194565559717632396611750566424,4679299418448537588327354472776467558297398313112249886696174817772058079983820064927145110950700822745422361,74556815046993198241741014881649742151230911436554197358492025725809787543059915736554069934979035378767875906075,2384668572621533549006481891095705930354776115003522146069832782254834065700104608615195794139413279787836200681342868841501932231198,4912447133983083493438234597919,571203542291081248575116512790096137487475380018585191247091652560065683591784813789741176468798414363168,25962752060549764136460023461878307,184171330031448275549305191555588928492453888793128,233962301535207383162880075824964311593,5120292889207398985756129335850,353589251451745057640261645543064508971,5405888958839071181325308157636689384497292465176404673708732307642929,5405888958839071223230579541686661831498795365801500633051075119061554,719027789233983730839819164772724603188601384356432029235219701094137958812913937460960724779135506946611,34888101789465955160890588653886004,285804709201811064169026026941120453173,44045426392710527726035471663130125632629067416792414177971086314632329260180315764647246953852607643435608657428914429336118,157130338433506683903088477199329891199830707313207,5120215518397971807012783364664,5376638963953921841557064412003189164139290456151417746334361122391641755392971114600867479732894224262692758661900638777,149024512430268896986273480492660293902351555607755158977177970435504207428528022258397592998680894022,265862475864986437616253342092771203656,34401432955731096933360189470579273,40891873363220617461566728757320266,5009572180864607262581243374022158564055141584807271403646129037014666442039137328105150041740890824140495438,1682412520169760777466297363884065855478353,3495992240590191189818653907538,76562286963463593531123538973317674290236074092994555456535096329255483766328903422625671271615142485,571203542291105694501898497794677492672737996337345704629029795954991148801333230199299789096376550398550,18724300369959686885645022087716946226178906307041394183137002355342918923886686321963585516345995,388075961733464935182211728,126832664879801542847767832889057738708615477861764753358440293120530929995973524522637970,571203542291081248576330888366160921729485196273896418490530934745038955933923683736563308657694537259667,222056717792738146367196646689114541025075151605721733494054756958319284461084231351345158940770701290473822637116039492014283413,18724569265673091910140445232496939940686605940411892376263715924559882976331167085003670839270043,24345959500640435186967269067630378624190311494891514390269130669066714392623438011038,8511596058176178463965206460963996182746669748732412261420593432680649245961176217337955598047904,42269215117471162128214846781692577,87771946927976529643621557495423669830843902526593781980343182888301541245360660883223790701678533286,10714348990231509966251539659093686985799690847939730126190479116054434987886489108249906254027436,213355697807280571703970328307256924847,38483200975584932143329587400737616985168899572785199100500124116560579467489425983857445432940046892330695891632,4697656369089957537027537524504102730927840516830822079793956785008631738290610135641632741691044436868438705,4697656369089957537027537524518925022975792836617813734644313216020238811661535961005688438130267413037554354,38483200975584932143329587400859063433707852392663693903848756272330140332046259107920077809690234435917209246388,38483200975587119861313772153542940234022466191648352197336469471773868178513451589045800056299443044863612918453,38483200975584932143329587400737616991501500484073679172247018936746390358657206084388211977731369845712073366198,4679299418448537588337302941119128645716691471286338831868838976866800011681246148201043403996461855473244855,4035080688893186663101491862295806462468952609892730535476226719205626583602672365830742143619720123712555213196684794552,35534340886376417390197103740549503753158538128575466010509807734358855460272446636203791151968438913963889535711220378737337,38483200975584932143329587400434008271800909908059676274349243497646471345436389638121793391935637013068922329786,522114914923062781349752894193004864416471122144296765763444559373315448151922767491196328426888855151594833558215355,4679299420636255572522055746449788192994498570946544211254750216258120314725452332654192048769120828687227580,4679299420636255572522055746479438205176287913536475897559070980650161109490929791686470724743075420654639805,4697656369089957537027537524504095493922141864808605928728317740446499320578537165956478843015878976051714750,4697656369089957537027537524467047453341414804220358213772037415370063989593877515913490649193925094123084479,38483200975584932143329587400676908588619556878548994636679382927007611577344065942092647566111911687186991389376,4697656369089957537027537524496692942173687191395771646478178754699773823922764844813037650369676428355672769,571203542558136666567633758108832533186140924880448073667515858214502476063553983695892686196627097098946,69726994908579253976602891647143355584860699279295575205776569534582950418870912601374709622486702787,4277166614963834361303520177937695055431603327658233721587264228712969335603414134527251771854468203686934016272975895236,9101173711790894859692167258535735455093448310614192709826194557525817519035320076111305302557783450227677894,571203542291081248576330925421439170776766991966187313735797382081270349320279029080846246341569987844807,571203542558136666567633758110641563549351239799421013730753415844267741759826069310125724618802111552200,38332820835930419923659185196324717333495785417195524679120352872807326713097063323948744372762731815137901124297,38332820835930419923659185693587186052136365229953689846686292773705772852552280459829644301420558490500451113674,4697656369089957537027537524496685704836650794834274132336082094718170145231691370174860115901747597576084171,573444380992426457156681826723500374795679874899206204746179114221576045127896698086210208960657129315020,571203542558136671541048477157706555465224608780380008299699135537292339983542405012925559602190548572877,4679299420636255572522055746494259592267205322251409442684649415868016818211099911780596227127159965039565518,3032734707991435641814544391611203216480976,87771946927976529643910591740036000618060921325323442359495213283131960642824009398351291096152251120,1682989526779119289181063189408373689480015959473837157243525150521077111186887686142407960154293531618767594354847708610083359664878809633626921,24214367870761789830501937416418991503717122008783863073379407130964837973708066227463989590875989598327001609730546908218706833052900161,1113240908809296669176692724017066966237512434466676653065866618740207873802330013443758139228049513749495,5890275649404794771955521673647386976679599891093021204080379720299171925870262425887180666457681606343760890,9101321536311377622337884009914737407958988077924768231494679028631062449601411550619525371178437330463726591]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 15562107665509377065437327291760503427869040552784377347197696215029203222004287842792795618395864070944418050180673354583876444867361928268016204831267607763066563274176543112167676925074301016609833016724736467315031903242398651999269073004466219892215767937891872790963941640118698171939171168367669784602823763007836849844479113135213882827686299885374460728874451728658587681078168229726479920251490407399780774286962426092102361466086669563339469677037213650009260807457525505518424168875733548011399176993221059533747878903772162355319273191982968924588601645572817852540503821569805761973636496094469114143318792576152680557432020114091826566390260213836484301642227847199420315934881066280840159325878075832852347408064477167984316493466063332406348439953823675392280812405288620178264227487592526697301524713457174453979794325084666578782124628467066269977485831171788873393016033874679702788906585840492175871384543858752662874455528218453528635776741697500359501951863075622846354576127089668118019825827559361082652208134626784613195132278036696419447859529383574540344525435819857546952907908932040182234931172265136590134957827036641487682014988358254190518648566923646307561240890475825078437152891380058987854499534604232898051030470068112669125851736599337079696326060704919740725422070630663830178925841192757874704722452528357092888947652861205006082203317819464650731821982263744388384005570028941864496757645014909636326131631919383627151610611788299194502001006500678428761693048507235419733926889483669961151526624686794204673434257592824784231634445151230728229839065841891298859827990792140543527704482590858084459540563893311769646650182345288862673934540369742682473371348154754143338931419081325280094763326347444413009217870516736244629610656193592537180453098794068242047126573672895217568952009899738944587894803268520119767732876411086024952819307276236480011026249518746924863078639481156174603355684050131334763650996566941814886815616665549314455472932013291684766351656103159408921559164637613482988204841255555861645541206762894676249851087842575805225030426855962122332214373926691917767903576927368049117528947449049923499791334678016320646352581547270142728361701336814933317987969189961742663398658838355208432129902676360272228706566721423543093907322977451918554170670515355580110279979201601730539898825672524969761333037737245848732328187258475488987174346467982860439874310954494933348373147574570262800430331394644525729715771367968801978105323197641971954034553234078499753000391542775471448246653269238234428924453971511539501158001169516802040741349857462134248756145722076344635838576807302374889112857673640877390515470663429248107747913238788168233155385241995316008003211616924469813779667709654813323400184343111904784425318627925393056651179585122243442464324484108213434295199642093560525943870111316495704584685002839621493864959385462405350137462168496811400180782789712241209713869185358867477483606608898135628575934405817155133034643732265903322464636542434080287288408342424254997702138927357355687632407871572899902151895885550276115945934598587361569966233349452873581937377688017739620149212398666775032892114758)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [10714348990231509966297677557392579474441056604635677123832299408139885153941810781278714804149511,10714348990231509966297677557392579474441056604635677123832299408139885168450101532553947228773719,5890275649404794723065165300724277402502920154969425829678207557636843005265986200582483415203225190732504419,87771946927976529643910576361399148787003716632301995893132451520712122237436597907890915045189721453,719027789233983730842915426714910810559456343696797425652999906152121339291848235134545736479272828247464,10714348990231509966297677557392579474441056604635677123832299408383303803926270983684945220836862,126832664879801542847767832889057738708615477861764753358440174268613981047012842157481471]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 45106903953351075637388824497214118621013732221239482524740928981086221593308083785039467233917796679425937116474868121522547775364395754839872889014444126784359614141901337091413175472356798365633961400934539982164175115667394451023911013858365695065863067034126667533296530285034256927877184523099870582623786994525094055129063201785814032460336054064387011105230758382875710796457825930634052487284785426305162252747844614484963553293895034596562264687049943017943141450597990638850474874186639301618056070288432353158713604700408932432763162038100675760096206905760103707920569562037861465539542592230334895423436780241634284219924273393239745103893077562496567814588211877020678947672157966107494353074010291782874459110860961937724643387082018929436443026812938755074673835114414070384612610394290628132059118976339183610563649313719227314616000155383809685315659350724585770840825938253711523347858946689916725212432301575741564598750844394938493792506994207617858908691170531802789165371252428978719665657454506668350027981485969545694880568091868726860152998229765524739658244156111705280575915528104475164498243425055180295808224962900642567834633874101335012791095598670439126109308864270884419036296210600125489482393627810079818190596225902695693809671159134689740081284124187472054742454418437238878429465931067694343438228413389104715208147228310311328500709903623233807660248162839735802089018649940490590358146639686915088548131115860967629971986749708948189897415122959406891665188460043070045432669006233864991056207860159409903011244037941146849349022108744325814176938403195192806204800077007716890936957426045748362114874873840587713716767835144978068466243063833434946825821809207480813674194462951967805010144416359562954025927599957319652286786375120534504178279644260308002373948588572539926637383755124007681391077100505850369526749441381785255676915879240863773872960258884634725062086178224673692372165598328020400619188089305249191552629204960101605146286145939706784788359253498523526173946202079977108173992275732939219581548528832975278850117550370434609147761519015150006337725883994245623599725019372346012870993568598753703090126547091004386189615824844280941253523177764784221089155907578888951029559714357649714684173156204852107014771479030213040521568162037549229265477819530101327132500807508450439279142792829031213780074594635673271165117592642590889990778602946752260289666192682427419380008591189030464387037199417032333983912988076017119026936433029791477164671874440302775013778038940832926185891854530675817570261017007653042662699588065589252051896953854866535108725001066642347345701392671118767607463582307067392950717561480000006182681887501068289160847822917356242781144464362785508514448743101545384551465672715363170141836)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [38332820835932880680975270540169328740254871044033776069022930844179602139061292271396256564534092990963402251862,34401264526974473646414918148333145,18056804421236223818499765512488435099849716084666066827698860875751515976771772506858042699456091,2828361385378760791429396106864552944592324871280062849117590970696279732456447435434573245224868577560265985401697063998560472768129,571203542291105694501898497794677492672737996337345704629029795954991147827718148102133910509109177851547,1631424597224032663705731253326396390288455329634229969,233962301564951795799655928293380366135,4536115777825301100790985236290,285804709201802601688288722337874255684,126832664879801542847767832889057738708615477861764753358440293120530929995973524522639208,4679299418448537588327354472776467558297438756323862721383734485625502958042583445303295046650852166787506053,4679299418448537588327354472776467558297398313112249886696174818307314091661881735159740182846771505402060678,4714346501600092891179363770247,4679299418448537588327354472776467558297398313112249764090541949594180346867532999043434580158205032086478728,571203542291081248575116512790096137487475380018585176280583198825317141078898950797970669784653585555337,571203542291081248575116512790096137487475380018585176280583198825317141160028590421503171095071765405578,79967857157701922280769362713956123575645536823543587207973759414000387562363611121206657739628107922519630126987,9780049302123956006757115414080888811694040589193569296793359394344664452806198661276647304228383089441742732,38332820835930419923577687840984822237572286981015550670105078965078709144201794004246538498179610131437119971213,571203542291081248575116512790096137487475380018585191247091652619959369720086619322721426568093659930510,2572472060214820864114265446755104061605414297177943131360332287258577253085117502135704440930666870049621623351732707215,5376638963953921841557064412003189164139290456151417746334361122685889881263043249834931045362486158077978290938062151568,5376638963953921841557064412003189164139290456151417746334361122685889881263043249834931045362486158077978306331761811345,4679299418448537588327354472776467558297398313112249886696174818307308647144010980337284140286968198724689810,21073691117279812518824062539817812472671553922481710132103842097222264857274013685186171763168321296127327121028755008626579,4679299418448537588327354472776467558297438756323862721383734485625502958042096637752572400697366606560468884,571203542291081248575116512790096137487480316934065273606412901077331904057843404492716198854403670777749,4679299418448537588327354472776467558297438756323862721383734485625502958042096657569287387659727593539739542,69726994908579253976454652440197282408139084474924948276438378762856096323107782079830393028914290584,69726994908579253976454652440197282408139084474924948276438378762856096303291069158939412487854989209,571203542291081248575116512790096137487475380018585176280583198825317141160028590421503081018681171484570,4679299418448537588327354472776467558297398313112249764090537564776998023041572513099636278297672918004506523,126832057669785506433075934861705832739311991847008116558525765265608342746915440487210908,656327998529531474799446339355858052263096979510671111613081191734117417146367584208365606123350361093503209342869405,189559041062657358104011981181695930352072862253441192903426606423177261208803535962218306998200846012886995335464455987794124702,571203542291081248575116512790096137487480316934065273606412901077331904057843408120083863432259306626975,281816538684205373991343146058984628128,38483200975587119861313772153542969884034647980990942129022773792538260219308217066504832334975416999455580331941,38332820835930419923577687840984822237572286981015551071815064111573829271106980171475227357221944922906374021030,571203542291081248576330895785901331601153225745988338074735965884983648957897170232170839316303370624938,13384332785132647569291454690104519617694437257581493086266101417917659811167611721028788291739602,60277676143726104665030192153445635009946380823820669500970530149837238947354372140555664360725508188018483240917,13384332785132647569291454690104519617694584395113079215856111726979169406984539635529810037546967,571203542291081248575116512790096137487480316934065273606412901077331904057843406911158043817630131920876,69726994908579253976454652440197282408139084474924948276438378762856096303293487600874452104910053357,109644454175806648887635596821336224708152830014107591362691902815581469291936990986917082865472741359,3804611172587620410705375929575498718527918613922198562701144264449348869399725915476950573410926036979670410659824472917142798172930922456198025905719798370805495799848959]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 9285716352471102744350525100288440311066084769667621704657919076061692260025689224305170961723024291517628865872556708562075375948723579713304179625354508657589795361585656531042489725952280587552889729145649110741907261363473305596839795083200393933652949184345266686501422471142177933737412637950286090022185604740782543867701303628662886151302147004386032291665632129495953948231232217226275390928670793138251257492287742478505396569804811817861591338341945579027876544124162417219294612923333321576927341845511446247667210587179092799134342123592494485791142397293108158404542262949516488123668304783834853839840087863145220973975438048235345097586571910672662998021795880415858327925366765519707038307796368994105766591920136480334797034419358099346660075625665712050237250580698976578114200151443301312651298346022952387841876469953844986428354742282566952816041016837876101267932784469330353810880394658521969568134464836337227811786061000264080250012049581697709764795584389314711480384249309908371674674770838782454717909630354193450728837817541418649025621629078301670944922764294914316290189348957194014427167739903836234696245414822479454461862522243291330350760914336043085002715743952220850559020624710878124996259451086976591720451978369089516461042869957197872010860840503895808153314960674296358941497927826031974697756668652627677218654042888180367896656875643055665258219593154484703822287941283622769919391360237626573352796222163736713350943714498549162100217260626759927827573193893520294130681306482348308969875554814610773481432916575896121663531984345231157402398463901803138928382567995562667770766914657270776503488424598684781267660025514749723520400399579304498085381146897488461817878289157788180423377939931000673949946760668984991816132275394420415124093188302463212554864933730888594474161757984616336786365743514884201594618044767066743383116811798882887311121489508889771657080744655997555980983842783183131292085759495020535677897396289636946013049804524799347487759879461759588424176110052642073444437416072935549567027039525217551612132928076971557017289618679028344755583378476177616279663464565521006381260360789995598290372353513117729459714956622546561129532455153254039322576908522623891860651939862677520226289479788023312183075834427255159456097839137324220316255035668145786760254742702223981229386728034636594724611814662159854048882296589204630526549565787813836657688547607645237281029278093415692244468717280738966741447988003835176227802917603339618150982128712991464545797642363100458251528962050882629626016707480702096591661776265637934875390090709682940325508911937030538076308618153297745255376775629984278359471062978216235640481534882209632839963082488331616804137866849353429551507642550814983245596448874229574578774173264423946366280975148712678122344856454620957768797451084728060903100932978332329990703474494810089266931354576982580630779128807026926845711731884272689107336233643827750326472219442598000117282330720617614102534983955389964526703899677)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [43162770219930351466335282869772316,38332820835930419923577687840984822237572286981015550067429716657920305968656392484954851512069490247767991361771,4679299418448537588327354472776467558297438756323862721383734485625502958042015508114157794015670817555325193,38332820835930419923720290804391188511773364551580852154640943571450921564530572004000384458107562096007604969744,38332820835930419923720290804391188511773364551584143967224608113030369273876732875591651190940326147130719838482,4679299418448537588344762061082904230418720514635400307606582951243470888032672733065118142216517768110514452,69726994908579253976454656963657146448301523835684844273686145645483158007304443077162598478366482709,4679299418448537588344761878928057332871731195258502861259867156159334303176444146112486708506574383078285590,315254382391991764118156041100408828787308597068796678321474610864674201357999221921279119504762093956506989266837783,571203542291081248577180746720958994773241661560639344166906541883033208191700649064569806995136285090072,35534330794536077216364173459053414514701738262241975005953716300110762681206725092822803148420385056656473894495766750273817,38332820835930419923720306221411583911402672062559108482107096157452735323075718524703229558344983819655814684954,38332820835930419923720306222625781615437431651688619524242470821425786316443586626983483954958045022505186468123,314022468287942000013948418793347663770192174948479386152384067219188317902285968242071742698995986805382510639423772,38332820835930419923720290804391188511773364551580851953773688039077137121785310461355059142832187873158500557085,8511596058176178463952541701203664723872216672247087021499142028270133801495220035063782387589444,571203542291081248575298771393943751251969249258581806873326711426388324735898139305699140691956238229830,54886124739479977094916709431995687384055810536410292950835714273043718471,135891462832459586140775884488645700766241310095542127064383489786077300156084638328129231618076746070,314022468287942000014048616526412363821874654089859140849170982274423350203738296240175877911925063894782068482220375,40323955940015349806644226378113370,314022468287942000015116748567295908033982616863497564981770327159549321794104143909370100021679867428595629505487196,8511596058176906987035490745718966633394344283272002968933489727987197231042776976441168015499613,790699620983673465577657317750914820088494040267940814352019352324978634076681195255212316609506590171506,69726994908579253976454656963657146448300519352281623073869223938912814043697484876944451183937954164,40323955981118827727593615576736119,4679299418448537588328847656809388175815714809880302839351267179255344271774617145036099876872583495161061754,135891462873202791980105623546747681092390863258391913969133192871562878597257635597748822228269638056,571203542291081248577909529192663377594725976747208231525589115000310926576311619600192464104217435546026,76562286963463593531123538973317674290236074092994555457070330560866922299869317168262727001767518636,2834736740212121198614518977062724350345986316335150850901554247890343460206145647848473925469783927428016429295873401277,449627133865852886068388288111086955144797215858330664668801026029176828994034,1113222863857277271901025571949682756153767830193017757203752857067510030222461612202140788009184989913599]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 31605766081775462936939671144277407798372984724932136204965493401011961451708168487516886146567997635574243494064255835193861848017563969282047108786698106858881898209412936727841744092772915369501217492280036230074530193106725192606784007233145653597739414094764367192212985263087698949865566351884428023131681428606924788756744591791666821125349797411474287065539680991418915962062324231901312345257593110433551416973027095225565084450605786469864907728808996730426101076385576461556707928300723699342168909652272977719671369164220534373876326826296093535332739862236959772105066884173405486765897806161972395499671577047903372641813753945906697095603015631811297041781300915719226841200508058569308781945488242561030691194490416433856218576638807301245709402286304163284121204054770103220017231700331464879140824060130564770324855329137924157446315895922251114320623940516366695827228492401280980807145494966012757609856672847738951368539447036942059922797939259440636310104626067314422816871957104114340147827348919149448054702722140481693564682733269681332698474332904288554940146944113916155538305148748785974156563894615695377924910436758319769890874430858228624627615633640077068437125523839207426031779445866012681232113523991607227423148236221970683653330689953297829883524843114889079440949192196700174315440443129934669547621285241590284460062594449824911645233573680824361529321837804075852313362829808249883503956785601597246412992726666845577189240588653958876668514859364300268699711380319918272637431951393894022590860119035967046154056861499931136486597823703065653742536101411815782795296926947739374490841251970149541162136799412182465518576860470957372761600866792565413077538380559623131067047734159921608859055638308929531148504911512572065836854976644643328561787167402230969701918211145496566960883851317339333276017490876582488934898427272921913378222422314443580648306728935126798008732512113688491915708191806014225346114347646618491796591014082508846080279972817175576808764737380575164460414137837344282266261711070764071746056982097157956186088578165863434149436314673175815584531587683920442191217597964159206131448585187819477888637847629165101441233887531868983173271689095342067283087253693455454074471990621143121314726500055731236000996260166585666380253669276245440963064437831196890143181753717892818975181231234799723549823557894811837791045665195108280384822116326429235315521984463292003694800062243250962941791877845753344386140276246535966441064437275863370565678481163848213172818192907223983949880196602114313603996362543442436574370552853143770134254640629623824675162471915578462365447889130468951741758035550749136993010593914801173997561285088520138686958411536578877823568566976137091281631561633734186312838681445675727909056727016407136916453143225925157915528625542554105540301500850606186544548511829677106107185282763711826739748101567119221929541607450377325062808750145745324893)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [69726994908579253976454652440197282408139084474924947545241561528982127974448875340225445447698850319,135891462873202791980105660638389008319551737084108612939911237434998782986140333520769110571558740690,9119521700718815411413200210535340615276963274043722463263419352923135188514293639103043305633648173364912882,135891462873202791980105623546747681092390863258391913969133192871562878597243127307249768366723933054,145742167852007183474010844868960882314444511827310375246052651856271073024612185914955407893159060462,1113222863857277274387823953324152111325674019137743335251351912429653224763239229343670726517741529965565,109485013075526207407704170983201549462529196127429215049753599]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 6965676034020087833140086645666558043978976456436432558822972990740277602139080358752963017869792657127757056619651162236464947277210983844386252449098089870668320493174804609771392329223079210558864177634769844877262711527325111600329999793455477083104490826065497384835549211506896383365274906804166725237375788971782664819117563909836491635010851872133846236946385663954290782808730241003897753379774530875012245239270886973290889786502658897636302385548703001732541425721747395127676472438020408857836130769059422602070287357439225449939710586509333783308385618499154756393237506184098902170621715356439921385687903327990308027897756832498203315477982611707102388607033952431598244839567527863690361353755177458549636910344196367665946226463137866733506430979337612733505938751148388888147356055154036791405566999018186857512300966730380024960555907851912467005366095506189245013906789851168309594885799686581729485076583406066407789853106875872487553707794545655230452482775345901632304657515536801415793069972765065929369514602848905199033164396590535904507539655239370655708477687447146884466941740462442522562676934188816164396054846872675002910616256502140759218458032842425721295679040224694733352750770071287571651218321059018033428656113964821746033198774020313144186308212422155823896460818523352952638984733170161548905603938743199235443255833543076338497105260991671790122467681643683625792301522854655437958820825427302742773187310886408318828201179934832629233502931478314799070656166680260046896722778369187455672723437780220964939879000649937045249950269594457766631109560632106042498195120709898805103062369624545661734238616195681094552722993674115268691540477211169387949866017670571418916171988207785870674295123245546794975794348881086020165101035677576540389459147511804366473078367865568387590513595054303421948866091592555482075066549939504601753793389352627759610300835162072977913248226552466467294929392584537625176442398298620192883892464071071139407865758818029400841204081085918327761764610405932827263291541798294652257188015897709217068387096933685319637795726921650327142954078182790543025897431728409111766464962598375328775790726738681264949688625697479442103479467188073493809351143132337657217649715150376325693038518014582222291072853908477092936187576253982133727539763423160878987158600366612113353501910956291170691339822064936971464646049506133223548907531030094754109872609981361212067706822447363627915401444598400191655300077609802133234305665943470518727237492530223144665075141206789554006711622780318922368660066828252564708830499427305863645259650684947240323323888966053943839223949294900005845603122379348560125033850314716733322489413821218427154291945542335101966272506440597344329004027108324436298)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [8511596062155614295119547991217681649528228001875546350719494321115175344658548006346110108017992,76562286963463593531123538973317674290236074092994555456535096331249974836733720266813099697611318603,233962301564951795799764016896077210957,14185327923602988850189587830106826225260591981333466899976024115897469280100091568063319369688399,8544987156874335663865233858162655663270167829486952302373471110024681715008038525821917490947408,573444380992426461633016165226097986693846776615464670976934802654877413764847315307203224243539831530835,8544987156874335745385583969293892723596390569412976579103806051570673931088911701936937680086356,573444380992426458151510654499508130752932061095790355616247149909066070355249634423081054599845519664469,4679299420636255617342817169027555121870301175024159506429445871718529925457062442725836811200044783953356118,571203542558136671043968096619571886624988490233543134969786621079026345673228141266851510568832110536023,573444380992426461135450072958228315022970089258078472676599474164413353998538448805673829438415735727448,8544987156874335700921421702164473680945132326076819963448131939964697339937199442898295898350938,1039013190695371341334877486265222534314236650208883659965508675818436814637242806447550604635,8511596058176178463940781788239027352996993249451892803876430130119479140202299906637810855159134,571203542291081248575238063003726788357023870543340392628187998700712185468493749409478651185675393672552,571203542291117916717756801186891031947761788694232981478932950371837364428753436791708761546199060817258,314022468287942000014248869388086326956041400536564310665906888572493246007010920644964235708853038456726322430453106,314022468287942000014515871841648454071483751707195638210847507854020542236214040358173100397189254062344048784549258,38332820835930419923577687840984822237572618291805083413575552906244120232282849660801277233747743559340947252623,38483200975584932443715001961208019462883143263072892056635981748173224694669661683559821041040830891655749019043,69726994908579253976595471904303786106861679376480352514684441587999050682637646010709347910732064165,2572472060214986002747796584399471636634456970878993438533754281973054241668456720920510723953464932869587645384869651879,69726994908579253976454652440197282408139084474924948276438378762856096303291067092868032041935021482,126832057743897871299019957975680633031649364105576894064806101863394770720358367738897836,563979546506731917426944143899103662091961115031696655500782186028116973771164360271754517468141075195163254263489965,69726994908583730068085528923504995243994590125702711108356462432202204183456864432587497270644155822,10794834846150292915297037357214100858006381999,4679299420636255609190197172318113098496474833654530878309975879534524703778034111111320252803778116271056304,4697656369089957573695678950342777624579365181488158423621319299312466593556714960019505905544510502447719857,571203542291081248575238062991061697218484913314127053381141166866532804385251876629070594886268161729970,4679299420362849231924178648737673533499396833049082447366252991301186349890310984320397465519895763862267316,38332820851612461108183898714154937776303675943405185949255401459951376112257645494430481981571397185355487749557,571203542291081248575177354593607728746225374341162823410486396767201123265652667711084171864547812025785,69726994908579253976743685778527550837003850237291473036736627173688226065794741858447172117544936891,69726994908579253976595471904303786106861679376480352514684441587999050593505963477399945289895355837,315254382391991764118155898495953027730767256441498523511942216162867728049524940981749982935806200241020315602363850,571203542524761869131369456546540833717540145022083391027393034101251427628867502366403215194809048344049,3401739119604250887652372751731967369855617363679143003509435463523375363260851698,14012081336472872148598552440182500546455322861938741695073110619669422817665262690713968748129787392339931251067520353069317904017683040450451187199]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1359568816740975724549774781923314791243989548330494033160744355668831538906475523123918219152003369356140713912675696570103757520760473289844891093587480755319670566319556489146630951421987049382422865802942694146582060099504724201428883331489206107313203271307000073270499556177189973096478650869382836969769714977633672204393709202718041904258029740328168651789720940652879632290135439605569396936236201591732566044289579853319983105995472970058805372891514915885849902378088845132087504008630392357911698866801471883402671636952940390797464379650640600477795446594400363452318838151336264513184310952130493119388369809796304161801432358943639049260265922683199973511379210290837454170607504244622959929426013352574904488024554000711673323120827715474294235340794091534868130015920472951148323564192344008317658831916508486055941955898596079412967471424673314835823147546728155793072615659587732194550923168832074508029225478280963452393643273442802870509329504852849086022464557244375585502009532286513042401838424052683927129881864705570363184680144923236627777335736501698018784884097801721310540700078835182609709309418269738602302172500677996411995810354020337245341192012492427990765531532495564216532183414857724306102172221068308000034920280107479704946153124520517305651899374947374462534633190679899017874433588828742746576627747941188772275744440508255278367161835034780964598047568307898845288522080162234193257416548999262251965322657776610296142550324508826565875097992886693437898992885326966643608041339584150569535278089311255660606479442482402358316556670194761001034205118126620774559627409040283725316502165908227496149879855981839090060083954249467064487610848701294035157876234372024312662247691892537584082021701442181762794815937629551477832907418039736871789147699121898889532924741154102493793962981099508697509196705449188572527597530472962399403538381897051294052653202438932106003468710640445330058371265808311615514836765184975678666195571371977283976015571649976754986696800082494775182529951094216846506255729627400073328430848076760383367858319586643461769805534266690052771780794845068021199368583778243761497160868997272199212195915300404531053775996218125710897653552942109993045307554294909697081191936171183644279068105051477747366113336781031015918724141862607100373160517665324854531835116963884540813718633758498470771298916538178632620282705676020228045690647417967147153377826199580277318919805952193742714343325699825677707737012486330984587759000700240554806124681902973063911850388870936722358064687631943954264384392805618656955352603096576222132962117747185307056833187006086156623010046034949175615256145267203927909598693588626540488386290690787666918319598033731341048694364269374251717814911674560553748830791576162272075742867153307555456704688300857763196759507064747053786116778019989132377944857254080506676267605084029564793335999636255789458695570441785455442975565572845275808423618281242445324740449716025203079613852223019088589057846413108)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [126832664879801548479835496328082231062833824534982246907817859688030007725283516820334502]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 423 s11 9728 (Replay.Compact.unpack 423 9728 99150758684698385233842390603917007831007639812722501006432333525849464853494479124818534793819453553954547351586124998968681118097809833837447138205625141668314735389449205368568464019707667573397085075993339828195736205660956737938068407147840259072876634103732356918924051791643794446158150135377420824565430961933482430066283004627164277499479801709760503934468084450256132943049065622690391684676446522211456743070242006845319731408122060631460742863080215041387410907656714237077501272044511864583395585467245208244699728706126208096012695288161559928812872918769241236346211316808904414410651212065920347520716471835945376318375125500891567134738724111729347532608679540166843208264477100989907216577421185952092223421234497160486600521104132193501458622915793929899754077977833066248332158624294044817175361763421951762285835479683950621551849317376231249122151225154240165979962890042386455263894887537939714816603081702197247710208224399919487996263290288488355599098352138570614099130957472070910505856023851932350041789741501075488340857067745091075349270348757740569863411621805761412568683198101919953591193487703954333324348679197737400050692209102068289277681079865554784718142690123238745167118839092177656453021917695263112351207854956559387261744226501923333003858442228242123873971774621323159548614097393979091166150280815785383226508252732836506283456922648618720928215919686997867837466715137712497265500965764599789875469970845870778250063663313461521746345421764518904528988090848947369145295984045282341196207495049551034680789697420078847618189464867822178818738142931911435004110052996875587315333202450670122974962483929384818117480698752192411915591896054472662718590720730899065393899467827673226740430007796158857170895054750524393400757040044732655432274984024922850643731827747582905662293791782906240329871575093209327767130610561925378791331587601115120115148646079351727697742170228292720447400455298868606890650117458533207235544330265716831692702847890260670861095092782655613659592762581675192984676333080826982580720011683787882998051431584773023605481613889803631415562582129534475227292852730492915221194000405662998765655250871391421985521905093572262373467497630803361224915341149424953940349068540870600111090511702323261365318416330394062598618256432917146430665284758375671497366306851035679220667745094279610359368199696602340405587369455709263102501)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61518081344093305591787022505542911203219285209687102633511763248469564981256 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))) 10150
  rw [show get s12 10150 = 61518081344093305591787022505542911203219285209687102633511763248469564981256 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61518081344093305591787022505542911203219285209687102633511763248469564981256)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b36 : f 36 = true)
    (b38 : f 38 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b72 : f 72 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61518081344093305591787022505542911203219285209687102633511763248469564981256 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61518081344093305591787022505542911203219285209687102633511763248469564981256 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=53 ∨ z.val=73 ∨ z.val=76 ∨ z.val=97 ∨ z.val=99 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=145 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b26,b36,b38,b48,b49,b60,b61,b62,b65,b72,b76,b77,b86,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b26 : total t p u 26 = true := by
    have eq : total t p u 26 = true ↔ (∃ i, q i = (fun h : Fin 6 => (25 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 25 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 25 (by decide)]
    exact eq.mpr (j10.mpr trivial)
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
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
  have b72 : total t p u 72 = true := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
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
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b22 b26 b36 b38 b48 b49 b60 b61 b62 b65 b72 b76 b77 b86 b112 b113 b120 b125 b127
